module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Yserentant, "The regularity of
   electronic wave functions in Barron spaces", arXiv:2502.17950,
   https://arxiv.org/abs/2502.17950, DOI: https://doi.org/10.1051/m2an/2026015. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17950.CoulombOp

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Spectral Barron Regularity of Electronic Wave Functions

This module formalizes the second half of Section 4 (`paper.tex:887–1063`) of
Harry Yserentant, *The regularity of electronic wave functions in Barron spaces*
(`arXiv:2502.17950`, ESAIM: M2AN 60, 2026, 689–699): the extension of the momentum-space
iteration operator $T(\lambda)$ to $X_0 = \widehat{H}^1 \cap L^1$ (Lemma 4.4), the high-frequency
cutoff operator $P$ and high-frequency equation `(4.9)`, the contraction estimates Lemmas 4.5–4.6,
the main momentum-space regularity theorem `(4.12)`–`(4.13)`, and the position-space spectral
Barron regularity corollary `(4.14)`.

## Main declarations

* `Papers.arxiv_2502_17950.schrodingerIterInter`,
  `Papers.arxiv_2502_17950.norm_schrodingerIterInter_toBs_le`: Lemma 4.4 (eq. `(4.8)`),
  continuous extension of $T(\lambda)$ from $X_0$ into $X_s$ ($s < 1$).
* `Papers.arxiv_2502_17950.highFreqChi`, `Papers.arxiv_2502_17950.highFreqCutoffL2`,
  `Papers.arxiv_2502_17950.highFreqCutoffL1`, `Papers.arxiv_2502_17950.highFreqCutoffInter`:
  the high-frequency cutoff operator $P$ multiplying by $\chi_{\|\omega\| \ge \Omega}$.
* `Papers.arxiv_2502_17950.highFreq_eq_of_isMomentumEigenfunction`: Eq. `(4.9)`.
* `Papers.arxiv_2502_17950.norm_highFreqCutoff_schrodingerIterH1_le`: Lemma 4.5 (eq. `(4.10)`).
* `Papers.arxiv_2502_17950.norm_highFreqCutoff_schrodingerIterInter_toBs_le`: Lemma 4.6
  (eq. `(4.11)`, with the repaired nonnegativity hypothesis $0 \le \vartheta$).
* `Papers.arxiv_2502_17950.exists_interSpace_zero_of_isMomentumEigenfunction`,
  `Papers.arxiv_2502_17950.main_theorem_momentum_regularity`,
  `Papers.arxiv_2502_17950.main_theorem_momentum_regularity_explicit`,
  `Papers.arxiv_2502_17950.main_theorem_barron_norm_bound`: Main Theorem (`(4.12)`–`(4.13)`).
* `Papers.arxiv_2502_17950.main_theorem_barron_regularity`: position-space spectral Barron
  regularity corollary (eq. `(4.14)`, `paper.tex:1047–1063`).

## Source correspondence

* `paper.tex` (Section 4):
  * Lemma 4.4, eq. `(4.8)`: `schrodingerIterInter`, `schrodingerIterInter_toH1`,
    `norm_schrodingerIterInter_toBs_le`, `memLp_barron_schrodingerIterH1`,
    `integral_barron_schrodingerIterH1_le`.
  * Eq. `(4.9)`: `highFreqChi`, `highFreqCutoffL2`, `highFreqCutoffL1`, `highFreqCutoffInter`,
    `highFreq_eq_of_isMomentumEigenfunction`.
  * Lemma 4.5, eq. `(4.10)`: `norm_highFreqCutoff_schrodingerIterH1_le`.
  * Lemma 4.6, eq. `(4.11)`: `norm_highFreqCutoff_schrodingerIterInter_toBs_le`
    (adds the sharp nonnegativity hypothesis `0 ≤ ϑ` omitted in `paper.tex:964–987`; a compiling
    counterexample on the hydrogen ground state is given in `HydrogenWitness.lean` and recorded in
    `README.md#formalization-notes`).
  * Main Theorem (eqs. `(4.12)`–`(4.13)`): `lowFreqPartInter`,
    `exists_interSpace_zero_of_isMomentumEigenfunction`, `main_theorem_momentum_regularity`,
    `main_theorem_momentum_regularity_explicit`, `main_theorem_barron_norm_bound`.
  * Position-space Barron regularity (eq. `(4.14)`, `paper.tex:1047–1063`):
    `main_theorem_barron_regularity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17950

open Filter MeasureTheory Module Real Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace SchwartzMap

/-! ### Lemma 4.4: Extension of $T(\lambda)$ to $X_0 \to X_s$ (Eq. `(4.8)`) -/

section Lemma43

private def schrodingerIterInterSchwartz {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) {s : ℝ} (hs : s < 1) :
    𝓢(ConfSpace N, ℂ) →ₗ[ℂ] InterSpace (ConfSpace N) s where
  toFun u :=
    { toH1 := schrodingerIterH1 a Z hlam (schwartzToWeightedL2 (ConfSpace N) 1 u)
      toBs := (memLp_barron_schrodingerIterOp_schwartz a Z hlam hs u).toLp _
      ae_eq :=
        (schrodingerIterH1_coeFn_ae a Z hlam (schwartzToWeightedL2 (ConfSpace N) 1 u)).trans
          (EventuallyEq.symm <| ae_barronMeasure_iff.mp
            (memLp_barron_schrodingerIterOp_schwartz a Z hlam hs u).coeFn_toLp) }
  map_add' u₁ u₂ := by
    apply InterSpace.ext_toH1
    change schrodingerIterH1 a Z hlam (schwartzToWeightedL2 (ConfSpace N) 1 (u₁ + u₂)) =
      schrodingerIterH1 a Z hlam (schwartzToWeightedL2 (ConfSpace N) 1 u₁) +
        schrodingerIterH1 a Z hlam (schwartzToWeightedL2 (ConfSpace N) 1 u₂)
    rw [map_add, map_add]
  map_smul' c u := by
    apply InterSpace.ext_toH1
    change schrodingerIterH1 a Z hlam (schwartzToWeightedL2 (ConfSpace N) 1 (c • u)) =
      c • schrodingerIterH1 a Z hlam (schwartzToWeightedL2 (ConfSpace N) 1 u)
    rw [map_smul, map_smul]

private theorem norm_schrodingerIterH1_apply_le {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) (u : WeightedL2 (ConfSpace N) 1) :
    ‖schrodingerIterH1 a Z hlam u‖ ≤ schrodingerH2Const N Z lam * ‖u‖ := by
  have heq : schrodingerIterH1 a Z hlam u =
      weightedL2Mono (by norm_num : (1 : ℝ) ≤ 2) (schrodingerIterOp a Z hlam u) := by
    refine Lp.ext_iff.mpr (ae_sobolevMeasure_iff.mpr ?_)
    exact (schrodingerIterH1_coeFn_ae a Z hlam u).trans
      (weightedL2Mono_coeFn_ae (by norm_num : (1 : ℝ) ≤ 2) _).symm
  rw [heq]
  exact (norm_weightedL2Mono_apply_le _ _).trans (norm_schrodingerIterOp_apply_le a Z hlam u)

private theorem norm_schrodingerIterInterSchwartz_le {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) {s : ℝ} (hs : s < 1) (u : 𝓢(ConfSpace N, ℂ)) :
    ‖schrodingerIterInterSchwartz a Z hlam hs u‖ ≤
      (schrodingerH2Const N Z lam + schrodingerBarronConst N Z lam * kappa (2 - s)) *
        ‖schwartzToInterSpace (ConfSpace N) 0 u‖ := by
  rw [InterSpace.norm_def, InterSpace.norm_def, schwartzToInterSpace_toH1,
    schwartzToInterSpace_toBs]
  have hH1 : ‖(schrodingerIterInterSchwartz a Z hlam hs u).toH1‖ ≤
      schrodingerH2Const N Z lam * ‖schwartzToWeightedL2 (ConfSpace N) 1 u‖ :=
    norm_schrodingerIterH1_apply_le a Z hlam (schwartzToWeightedL2 (ConfSpace N) 1 u)
  have hBs : ‖(schrodingerIterInterSchwartz a Z hlam hs u).toBs‖ ≤
      schrodingerBarronConst N Z lam * kappa (2 - s) * ‖schwartzToWeightedL1 (ConfSpace N) 0 u‖ :=
    norm_barron_schrodingerIterOp_schwartz_le a Z hlam hs u
  have hC1 : 0 ≤ schrodingerH2Const N Z lam := schrodingerH2Const_nonneg N Z lam
  have hC2 : 0 ≤ schrodingerBarronConst N Z lam * kappa (2 - s) :=
    mul_nonneg (schrodingerBarronConst_nonneg N Z lam) (kappa_pos (by linarith)).le
  nlinarith [norm_nonneg (schwartzToWeightedL2 (ConfSpace N) 1 u),
    norm_nonneg (schwartzToWeightedL1 (ConfSpace N) 0 u)]

/-- Continuous linear extension of `T(λ)` from `InterSpace (ConfSpace N) 0` into
`InterSpace (ConfSpace N) s` for `λ < 0` and `s < 1`. -/
def schrodingerIterInter {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) {s : ℝ} (hs : s < 1) :
    InterSpace (ConfSpace N) 0 →L[ℂ] InterSpace (ConfSpace N) s :=
  (schrodingerIterInterSchwartz a Z hlam hs).extendOfNorm
    (schwartzToInterSpace (ConfSpace N) 0).toLinearMap

private theorem schrodingerIterInter_schwartz {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) {s : ℝ} (hs : s < 1) (u : 𝓢(ConfSpace N, ℂ)) :
    schrodingerIterInter a Z hlam hs (schwartzToInterSpace (ConfSpace N) 0 u) =
      schrodingerIterInterSchwartz a Z hlam hs u :=
  LinearMap.extendOfNorm_eq
    (f := schrodingerIterInterSchwartz a Z hlam hs)
    (e := (schwartzToInterSpace (ConfSpace N) 0).toLinearMap)
    (denseRange_schwartzToInterSpace (E := ConfSpace N) 0)
    ⟨schrodingerH2Const N Z lam + schrodingerBarronConst N Z lam * kappa (2 - s),
      norm_schrodingerIterInterSchwartz_le a Z hlam hs⟩ u

/-- The `WeightedL2 (ConfSpace N) 1` component of `schrodingerIterInter` coincides with
`schrodingerIterH1`. -/
@[simp]
theorem schrodingerIterInter_toH1 {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) {s : ℝ} (hs : s < 1) (u : InterSpace (ConfSpace N) 0) :
    (schrodingerIterInter a Z hlam hs u).toH1 = schrodingerIterH1 a Z hlam u.toH1 := by
  let L₁ : InterSpace (ConfSpace N) 0 →L[ℂ] WeightedL2 (ConfSpace N) 1 :=
    (InterSpace.toH1CLM (E := ConfSpace N) (s := s)).comp (schrodingerIterInter a Z hlam hs)
  let L₂ : InterSpace (ConfSpace N) 0 →L[ℂ] WeightedL2 (ConfSpace N) 1 :=
    (schrodingerIterH1 a Z hlam).comp (InterSpace.toH1CLM (E := ConfSpace N) (s := 0))
  have heq : (L₁ : InterSpace (ConfSpace N) 0 → WeightedL2 (ConfSpace N) 1) = L₂ :=
    (denseRange_schwartzToInterSpace (E := ConfSpace N) 0).equalizer L₁.continuous L₂.continuous
      (funext fun f ↦ by
        dsimp only [Function.comp_apply, L₁, L₂]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          schrodingerIterInter_schwartz, InterSpace.toH1CLM_apply, InterSpace.toH1CLM_apply,
          schwartzToInterSpace_toH1]
        rfl)
  have h := congrFun heq u
  simpa only [L₁, L₂, ContinuousLinearMap.comp_apply, InterSpace.toH1CLM_apply] using h

/-- Weighted $L^1$ bound for `schrodingerIterInter`: for `λ < 0`, `s < 1`, and `u ∈ X_0`,
`‖T(λ) u‖_{1,s} ≤ schrodingerBarronConst N Z lam * kappa (2 - s) * ‖u‖_{1,0}`. -/
theorem norm_schrodingerIterInter_toBs_le {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) {s : ℝ} (hs : s < 1) (u : InterSpace (ConfSpace N) 0) :
    ‖(schrodingerIterInter a Z hlam hs u).toBs‖ ≤
      schrodingerBarronConst N Z lam * kappa (2 - s) * ‖u.toBs‖ := by
  let F : InterSpace (ConfSpace N) 0 → ℝ := fun v ↦
    ‖InterSpace.toBsCLM (E := ConfSpace N) (s := s) (schrodingerIterInter a Z hlam hs v)‖
  let G : InterSpace (ConfSpace N) 0 → ℝ := fun v ↦
    schrodingerBarronConst N Z lam * kappa (2 - s) *
      ‖InterSpace.toBsCLM (E := ConfSpace N) (s := 0) v‖
  have hF : Continuous F :=
    continuous_norm.comp ((InterSpace.toBsCLM (E := ConfSpace N) (s := s)).continuous.comp
      (schrodingerIterInter a Z hlam hs).continuous)
  have hG : Continuous G :=
    continuous_const.mul (continuous_norm.comp
      (InterSpace.toBsCLM (E := ConfSpace N) (s := 0)).continuous)
  have hclosed : IsClosed {v : InterSpace (ConfSpace N) 0 | F v ≤ G v} :=
    isClosed_le hF hG
  have hmem : u ∈ closure (range (schwartzToInterSpace (ConfSpace N) 0)) :=
    (denseRange_schwartzToInterSpace (E := ConfSpace N) 0) u
  have hsub : range (schwartzToInterSpace (ConfSpace N) 0) ⊆ {v | F v ≤ G v} := by
    rintro _ ⟨f, rfl⟩
    change F (schwartzToInterSpace (ConfSpace N) 0 f) ≤ G (schwartzToInterSpace (ConfSpace N) 0 f)
    dsimp only [F, G]
    rw [InterSpace.toBsCLM_apply, InterSpace.toBsCLM_apply, schrodingerIterInter_schwartz,
      schwartzToInterSpace_toBs]
    exact norm_barron_schrodingerIterOp_schwartz_le a Z hlam hs f
  have hres : F u ≤ G u := (closure_minimal hsub hclosed) hmem
  simpa only [F, G, InterSpace.toBsCLM_apply] using hres

/-- For `u ∈ X_0`, `λ < 0`, and `s < 1`, `schrodingerIterH1 a Z hlam u.toH1` belongs to
`L¹(barronMeasure (ConfSpace N) s)`. -/
theorem memLp_barron_schrodingerIterH1 {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) {s : ℝ} (hs : s < 1) (u : InterSpace (ConfSpace N) 0) :
    MemLp (schrodingerIterH1 a Z hlam u.toH1 : ConfSpace N → ℂ) 1
      (barronMeasure (ConfSpace N) s) := by
  have hae : ((schrodingerIterInter a Z hlam hs u).toBs : ConfSpace N → ℂ) =ᵐ[barronMeasure
      (ConfSpace N) s] (schrodingerIterH1 a Z hlam u.toH1 : ConfSpace N → ℂ) := by
    refine ae_barronMeasure_iff.mpr ?_
    rw [← schrodingerIterInter_toH1 a Z hlam hs u]
    exact (schrodingerIterInter a Z hlam hs u).ae_eq.symm
  exact (Lp.memLp (schrodingerIterInter a Z hlam hs u).toBs).ae_eq hae

/-- Integral form of the weighted $L^1$ bound for `schrodingerIterH1` on `X_0`. -/
theorem integral_barron_schrodingerIterH1_le {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) {s : ℝ} (hs : s < 1) (u : InterSpace (ConfSpace N) 0) :
    ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) *
        ‖(schrodingerIterH1 a Z hlam u.toH1 : ConfSpace N → ℂ) ω‖ ≤
      schrodingerBarronConst N Z lam * kappa (2 - s) *
        ∫ ω : ConfSpace N, ‖(u.toH1 : ConfSpace N → ℂ) ω‖ := by
  have h1 := norm_schrodingerIterInter_toBs_le a Z hlam hs u
  rw [weightedL1_norm_eq_integral_raw, weightedL1_norm_eq_integral_raw] at h1
  have hlhs : ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) *
        ‖((schrodingerIterInter a Z hlam hs u).toBs : ConfSpace N → ℂ) ω‖ =
      ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) *
        ‖(schrodingerIterH1 a Z hlam u.toH1 : ConfSpace N → ℂ) ω‖ := by
    refine integral_congr_ae ?_
    filter_upwards [(schrodingerIterInter a Z hlam hs u).ae_eq] with ω hω
    rw [← hω, schrodingerIterInter_toH1]
  have hrhs : ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ ((0 : ℝ) / 2) *
        ‖(u.toBs : ConfSpace N → ℂ) ω‖ =
      ∫ ω : ConfSpace N, ‖(u.toH1 : ConfSpace N → ℂ) ω‖ := by
    refine integral_congr_ae ?_
    filter_upwards [u.ae_eq] with ω hω
    rw [zero_div, Real.rpow_zero, one_mul, hω]
  rwa [hlhs, hrhs] at h1

end Lemma43

/-! ### High-Frequency Cutoff Operator $P$ (`paper.tex:925–943`, Eq. `(4.9)`) -/

/-- The high-frequency cutoff indicator $\chi(\omega) = \mathbf{1}_{\|\omega\| \ge \Omega}$. -/
def highFreqChi {E : Type*} [NormedAddCommGroup E] (Ω : ℝ) (ω : E) : ℝ :=
  if Ω ≤ ‖ω‖ then 1 else 0

/-- Unfolding lemma for `highFreqChi`. -/
theorem highFreqChi_def {E : Type*} [NormedAddCommGroup E] (Ω : ℝ) (ω : E) :
    highFreqChi Ω ω = if Ω ≤ ‖ω‖ then 1 else 0 := by
  rw [highFreqChi]

/-- Measurability of `highFreqChi Ω`. -/
theorem measurable_highFreqChi {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (Ω : ℝ) : Measurable (highFreqChi (E := E) Ω) := by
  have hset : MeasurableSet {ω : E | Ω ≤ ‖ω‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have heq : highFreqChi (E := E) Ω = ({ω : E | Ω ≤ ‖ω‖}).indicator (fun _ : E ↦ (1 : ℝ)) := by
    funext ω
    simp [Set.indicator, highFreqChi_def]
  rw [heq]
  exact measurable_const.indicator hset

private theorem norm_highFreqChi_le_one {E : Type*} [NormedAddCommGroup E] (Ω : ℝ) (ω : E) :
    ‖(highFreqChi Ω ω : ℂ)‖ ≤ 1 := by
  rw [highFreqChi_def]
  split_ifs <;> simp

private theorem memLp_highFreqChi_mul_L2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (Ω : ℝ) (u : WeightedL2 E s) :
    MemLp (fun ω : E ↦ (highFreqChi Ω ω : ℂ) * (u : E → ℂ) ω) 2 (sobolevMeasure E s) := by
  have hu := Lp.memLp u
  have hsm : AEStronglyMeasurable (fun ω : E ↦ (highFreqChi Ω ω : ℂ) * (u : E → ℂ) ω)
      (sobolevMeasure E s) :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_highFreqChi Ω)).aestronglyMeasurable.mul hu.aestronglyMeasurable
  refine hu.mono hsm (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul]
  calc ‖(highFreqChi Ω ω : ℂ)‖ * ‖(u : E → ℂ) ω‖
      ≤ 1 * ‖(u : E → ℂ) ω‖ :=
        mul_le_mul_of_nonneg_right (norm_highFreqChi_le_one Ω ω) (norm_nonneg _)
    _ = ‖(u : E → ℂ) ω‖ := one_mul _

private theorem memLp_highFreqChi_mul_L1 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (Ω : ℝ) (u : WeightedL1 E s) :
    MemLp (fun ω : E ↦ (highFreqChi Ω ω : ℂ) * (u : E → ℂ) ω) 1 (barronMeasure E s) := by
  have hu := Lp.memLp u
  have hsm : AEStronglyMeasurable (fun ω : E ↦ (highFreqChi Ω ω : ℂ) * (u : E → ℂ) ω)
      (barronMeasure E s) :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_highFreqChi Ω)).aestronglyMeasurable.mul hu.aestronglyMeasurable
  refine hu.mono hsm (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul]
  calc ‖(highFreqChi Ω ω : ℂ)‖ * ‖(u : E → ℂ) ω‖
      ≤ 1 * ‖(u : E → ℂ) ω‖ :=
        mul_le_mul_of_nonneg_right (norm_highFreqChi_le_one Ω ω) (norm_nonneg _)
    _ = ‖(u : E → ℂ) ω‖ := one_mul _

/-- High-frequency cutoff operator $P : \widehat{H}^s(E) \to \widehat{H}^s(E)$ multiplying by
`highFreqChi Ω`. -/
def highFreqCutoffL2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s Ω : ℝ) :
    WeightedL2 E s →L[ℂ] WeightedL2 E s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_highFreqChi_mul_L2 Ω u).toLp _
      map_add' := fun u₁ u₂ ↦ by
        refine Lp.ext_iff.mpr (ae_sobolevMeasure_iff.mpr ?_)
        filter_upwards
          [ae_sobolevMeasure_iff.mp (memLp_highFreqChi_mul_L2 Ω (u₁ + u₂)).coeFn_toLp,
           ae_sobolevMeasure_iff.mp (Lp.coeFn_add
             ((memLp_highFreqChi_mul_L2 Ω u₁).toLp _)
             ((memLp_highFreqChi_mul_L2 Ω u₂).toLp _)),
           ae_sobolevMeasure_iff.mp (memLp_highFreqChi_mul_L2 Ω u₁).coeFn_toLp,
           ae_sobolevMeasure_iff.mp (memLp_highFreqChi_mul_L2 Ω u₂).coeFn_toLp,
           ae_sobolevMeasure_iff.mp (Lp.coeFn_add u₁ u₂)] with ω h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        refine Lp.ext_iff.mpr (ae_sobolevMeasure_iff.mpr ?_)
        filter_upwards
          [ae_sobolevMeasure_iff.mp (memLp_highFreqChi_mul_L2 Ω (c • u)).coeFn_toLp,
           ae_sobolevMeasure_iff.mp (Lp.coeFn_smul c ((memLp_highFreqChi_mul_L2 Ω u).toLp _)),
           ae_sobolevMeasure_iff.mp (memLp_highFreqChi_mul_L2 Ω u).coeFn_toLp,
           ae_sobolevMeasure_iff.mp (Lp.coeFn_smul c u)] with ω h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    1 (fun u ↦ by
      change ‖(memLp_highFreqChi_mul_L2 Ω u).toLp _‖ ≤ 1 * ‖u‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne ?_
      refine eLpNorm_mono_ae (memLp_highFreqChi_mul_L2 Ω u).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul]
      calc ‖(highFreqChi Ω ω : ℂ)‖ * ‖(u : E → ℂ) ω‖
          ≤ 1 * ‖(u : E → ℂ) ω‖ :=
            mul_le_mul_of_nonneg_right (norm_highFreqChi_le_one Ω ω) (norm_nonneg _)
        _ = ‖(u : E → ℂ) ω‖ := one_mul _)

/-- High-frequency cutoff operator $P : B_s(E) \to B_s(E)$ multiplying by `highFreqChi Ω`. -/
def highFreqCutoffL1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s Ω : ℝ) :
    WeightedL1 E s →L[ℂ] WeightedL1 E s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_highFreqChi_mul_L1 Ω u).toLp _
      map_add' := fun u₁ u₂ ↦ by
        refine Lp.ext_iff.mpr (ae_barronMeasure_iff.mpr ?_)
        filter_upwards
          [ae_barronMeasure_iff.mp (memLp_highFreqChi_mul_L1 Ω (u₁ + u₂)).coeFn_toLp,
           ae_barronMeasure_iff.mp (Lp.coeFn_add
             ((memLp_highFreqChi_mul_L1 Ω u₁).toLp _)
             ((memLp_highFreqChi_mul_L1 Ω u₂).toLp _)),
           ae_barronMeasure_iff.mp (memLp_highFreqChi_mul_L1 Ω u₁).coeFn_toLp,
           ae_barronMeasure_iff.mp (memLp_highFreqChi_mul_L1 Ω u₂).coeFn_toLp,
           ae_barronMeasure_iff.mp (Lp.coeFn_add u₁ u₂)] with ω h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        refine Lp.ext_iff.mpr (ae_barronMeasure_iff.mpr ?_)
        filter_upwards
          [ae_barronMeasure_iff.mp (memLp_highFreqChi_mul_L1 Ω (c • u)).coeFn_toLp,
           ae_barronMeasure_iff.mp (Lp.coeFn_smul c ((memLp_highFreqChi_mul_L1 Ω u).toLp _)),
           ae_barronMeasure_iff.mp (memLp_highFreqChi_mul_L1 Ω u).coeFn_toLp,
           ae_barronMeasure_iff.mp (Lp.coeFn_smul c u)] with ω h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    1 (fun u ↦ by
      change ‖(memLp_highFreqChi_mul_L1 Ω u).toLp _‖ ≤ 1 * ‖u‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne ?_
      refine eLpNorm_mono_ae (memLp_highFreqChi_mul_L1 Ω u).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul]
      calc ‖(highFreqChi Ω ω : ℂ)‖ * ‖(u : E → ℂ) ω‖
          ≤ 1 * ‖(u : E → ℂ) ω‖ :=
            mul_le_mul_of_nonneg_right (norm_highFreqChi_le_one Ω ω) (norm_nonneg _)
        _ = ‖(u : E → ℂ) ω‖ := one_mul _)

/-- Pointwise a.e. action of `highFreqCutoffL2`. -/
theorem highFreqCutoffL2_coeFn_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ} (Ω : ℝ)
    (u : WeightedL2 E s) :
    (highFreqCutoffL2 E s Ω u : E → ℂ) =ᵐ[volume]
      fun ω : E ↦ (highFreqChi Ω ω : ℂ) * (u : E → ℂ) ω :=
  ae_sobolevMeasure_iff.mp (memLp_highFreqChi_mul_L2 Ω u).coeFn_toLp

/-- `highFreqCutoffL2` is contractive: `‖highFreqCutoffL2 E s Ω u‖ ≤ ‖u‖`. -/
theorem norm_highFreqCutoffL2_apply_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ} (Ω : ℝ)
    (u : WeightedL2 E s) :
    ‖highFreqCutoffL2 E s Ω u‖ ≤ ‖u‖ := by
  have hop : ‖highFreqCutoffL2 E s Ω‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖highFreqCutoffL2 E s Ω u‖
      ≤ ‖highFreqCutoffL2 E s Ω‖ * ‖u‖ := (highFreqCutoffL2 E s Ω).le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg u)
    _ = ‖u‖ := one_mul _

/-- Pointwise a.e. action of `highFreqCutoffL1`. -/
theorem highFreqCutoffL1_coeFn_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ} (Ω : ℝ)
    (u : WeightedL1 E s) :
    (highFreqCutoffL1 E s Ω u : E → ℂ) =ᵐ[volume]
      fun ω : E ↦ (highFreqChi Ω ω : ℂ) * (u : E → ℂ) ω :=
  ae_barronMeasure_iff.mp (memLp_highFreqChi_mul_L1 Ω u).coeFn_toLp

/-- `highFreqCutoffL1` is contractive: `‖highFreqCutoffL1 E s Ω u‖ ≤ ‖u‖`. -/
theorem norm_highFreqCutoffL1_apply_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ} (Ω : ℝ)
    (u : WeightedL1 E s) :
    ‖highFreqCutoffL1 E s Ω u‖ ≤ ‖u‖ := by
  have hop : ‖highFreqCutoffL1 E s Ω‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖highFreqCutoffL1 E s Ω u‖
      ≤ ‖highFreqCutoffL1 E s Ω‖ * ‖u‖ := (highFreqCutoffL1 E s Ω).le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg u)
    _ = ‖u‖ := one_mul _

/-- High-frequency cutoff operator $P : X_s(E) \to X_s(E)$ acting compatibly on $\widehat{H}^1$
and $B_s$. -/
def highFreqCutoffInter (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s Ω : ℝ) :
    InterSpace E s →L[ℂ] InterSpace E s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        { toH1 := highFreqCutoffL2 E 1 Ω u.toH1
          toBs := highFreqCutoffL1 E s Ω u.toBs
          ae_eq := by
            filter_upwards
              [highFreqCutoffL2_coeFn_ae Ω u.toH1,
               highFreqCutoffL1_coeFn_ae Ω u.toBs,
               u.ae_eq] with ω h1 h2 h3
            rw [h1, h2, h3] }
      map_add' := fun u₁ u₂ ↦ by
        apply InterSpace.ext_toH1
        change highFreqCutoffL2 E 1 Ω (u₁ + u₂).toH1 =
          highFreqCutoffL2 E 1 Ω u₁.toH1 + highFreqCutoffL2 E 1 Ω u₂.toH1
        rw [InterSpace.toH1_add, map_add]
      map_smul' := fun c u ↦ by
        apply InterSpace.ext_toH1
        change highFreqCutoffL2 E 1 Ω (c • u).toH1 = c • highFreqCutoffL2 E 1 Ω u.toH1
        rw [InterSpace.toH1_smul, map_smul] }
    1 (fun u ↦ by
      rw [one_mul, InterSpace.norm_def, InterSpace.norm_def]
      change ‖highFreqCutoffL2 E 1 Ω u.toH1‖ + ‖highFreqCutoffL1 E s Ω u.toBs‖ ≤
        ‖u.toH1‖ + ‖u.toBs‖
      exact add_le_add (norm_highFreqCutoffL2_apply_le Ω u.toH1)
        (norm_highFreqCutoffL1_apply_le Ω u.toBs))

section CutoffAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The `WeightedL2 E 1` component of `highFreqCutoffInter`. -/
@[simp]
theorem highFreqCutoffInter_toH1 {s : ℝ} (Ω : ℝ) (u : InterSpace E s) :
    (highFreqCutoffInter E s Ω u).toH1 = highFreqCutoffL2 E 1 Ω u.toH1 := by
  rw [highFreqCutoffInter]
  exact (rfl : highFreqCutoffL2 E 1 Ω u.toH1 = _)

/-- The `WeightedL1 E s` component of `highFreqCutoffInter`. -/
@[simp]
theorem highFreqCutoffInter_toBs {s : ℝ} (Ω : ℝ) (u : InterSpace E s) :
    (highFreqCutoffInter E s Ω u).toBs = highFreqCutoffL1 E s Ω u.toBs := by
  rw [highFreqCutoffInter]
  exact (rfl : highFreqCutoffL1 E s Ω u.toBs = _)

/-- Frequency-gain estimate in $\widehat{H}^1$: for `0 ≤ Ω` and `f ∈ WeightedL2 E 2`,
`‖P f‖_{2,1} ≤ (1 / (1 + Ω^2))^(1/2) * ‖f‖_{2,2}`. -/
theorem norm_highFreqCutoffL2_H2_to_H1_le {Ω : ℝ} (hΩ : 0 ≤ Ω) (f : WeightedL2 E 2) :
    ‖highFreqCutoffL2 E 1 Ω (weightedL2Mono (by norm_num : (1 : ℝ) ≤ 2) f)‖ ≤
      (1 / (1 + Ω ^ 2)) ^ (1 / 2 : ℝ) * ‖f‖ := by
  have hpos : 0 < 1 + Ω ^ 2 := by positivity
  have hrhs_nn : 0 ≤ (1 / (1 + Ω ^ 2)) ^ (1 / 2 : ℝ) * ‖f‖ := by positivity
  have hsq_half : ((1 / (1 + Ω ^ 2)) ^ (1 / 2 : ℝ)) ^ 2 = 1 / (1 + Ω ^ 2) := by
    rw [← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (1 + Ω ^ 2)),
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn, mul_pow, hsq_half,
    weightedL2_norm_sq_eq_integral, weightedL2_norm_sq_eq_integral, ← integral_const_mul]
  have hintL : Integrable (fun ω : E ↦
      (1 + ‖ω‖ ^ 2) ^ (1 : ℝ) *
        ‖(highFreqCutoffL2 E 1 Ω (weightedL2Mono (by norm_num : (1 : ℝ) ≤ 2) f) : E → ℂ) ω‖ ^ 2)
      volume :=
    (memLp_two_sobolevMeasure_iff.mp (Lp.memLp _)).2.congr
      (Eventually.of_forall fun ω ↦ by dsimp only; rw [sobolevWeight_def])
  have hintR : Integrable (fun ω : E ↦
      (1 / (1 + Ω ^ 2)) * ((1 + ‖ω‖ ^ 2) ^ (2 : ℝ) * ‖(f : E → ℂ) ω‖ ^ 2)) volume :=
    ((memLp_two_sobolevMeasure_iff.mp (Lp.memLp f)).2.congr
      (Eventually.of_forall fun ω ↦ by dsimp only; rw [sobolevWeight_def])).const_mul _
  refine integral_mono_ae hintL hintR ?_
  filter_upwards [highFreqCutoffL2_coeFn_ae Ω (weightedL2Mono (by norm_num : (1 : ℝ) ≤ 2) f),
    weightedL2Mono_coeFn_ae (by norm_num : (1 : ℝ) ≤ 2) f] with ω h1 h2
  rw [h1, h2, highFreqChi_def]
  split_ifs with hω
  · rw [Complex.ofReal_one, one_mul, Real.rpow_one, Real.rpow_two]
    have hsq : 1 + Ω ^ 2 ≤ 1 + ‖ω‖ ^ 2 := by nlinarith
    have hratio : 1 + ‖ω‖ ^ 2 ≤ (1 / (1 + Ω ^ 2)) * (1 + ‖ω‖ ^ 2) ^ 2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
      nlinarith [sq_nonneg ‖ω‖]
    calc (1 + ‖ω‖ ^ 2) * ‖(f : E → ℂ) ω‖ ^ 2
        ≤ ((1 / (1 + Ω ^ 2)) * (1 + ‖ω‖ ^ 2) ^ 2) * ‖(f : E → ℂ) ω‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
      _ = 1 / (1 + Ω ^ 2) * ((1 + ‖ω‖ ^ 2) ^ 2 * ‖(f : E → ℂ) ω‖ ^ 2) := by ring
  · rw [Complex.ofReal_zero, zero_mul, norm_zero, zero_pow two_ne_zero, mul_zero]
    positivity

/-- Frequency-gain estimate in $B_s$: for `0 ≤ ϑ`, `0 ≤ Ω`, and `f ∈ WeightedL1 E (s + ϑ)`,
`‖P f‖_{1,s} ≤ (1 / (1 + Ω^2))^(ϑ/2) * ‖f‖_{1,s+ϑ}`. -/
theorem norm_highFreqCutoffL1_shift_le {s ϑ Ω : ℝ} (hϑ : 0 ≤ ϑ) (hΩ : 0 ≤ Ω)
    (f : WeightedL1 E (s + ϑ)) :
    ‖highFreqCutoffL1 E s Ω (weightedL1Mono (by linarith : s ≤ s + ϑ) f)‖ ≤
      (1 / (1 + Ω ^ 2)) ^ (ϑ / 2) * ‖f‖ := by
  have hpos : 0 < 1 + Ω ^ 2 := by positivity
  rw [weightedL1_norm_eq_integral_raw, weightedL1_norm_eq_integral_raw, ← integral_const_mul]
  have hintL : Integrable (fun ω : E ↦
      (1 + ‖ω‖ ^ 2) ^ (s / 2) *
        ‖(highFreqCutoffL1 E s Ω (weightedL1Mono (by linarith : s ≤ s + ϑ) f) : E → ℂ) ω‖)
      volume :=
    (memLp_one_barronMeasure_iff.mp (Lp.memLp _)).2.congr
      (Eventually.of_forall fun ω ↦ by dsimp only; rw [barronWeight_def])
  have hintR : Integrable (fun ω : E ↦
      (1 / (1 + Ω ^ 2)) ^ (ϑ / 2) *
        ((1 + ‖ω‖ ^ 2) ^ ((s + ϑ) / 2) * ‖(f : E → ℂ) ω‖)) volume :=
    ((memLp_one_barronMeasure_iff.mp (Lp.memLp f)).2.congr
      (Eventually.of_forall fun ω ↦ by dsimp only; rw [barronWeight_def])).const_mul _
  refine integral_mono_ae hintL hintR ?_
  filter_upwards [highFreqCutoffL1_coeFn_ae Ω (weightedL1Mono (by linarith : s ≤ s + ϑ) f),
    weightedL1Mono_coeFn_ae (by linarith : s ≤ s + ϑ) f] with ω h1 h2
  rw [h1, h2, highFreqChi_def]
  split_ifs with hω
  · rw [Complex.ofReal_one, one_mul]
    have hsq : 1 + Ω ^ 2 ≤ 1 + ‖ω‖ ^ 2 := by nlinarith
    have hpow : (1 + Ω ^ 2) ^ (ϑ / 2) ≤ (1 + ‖ω‖ ^ 2) ^ (ϑ / 2) :=
      Real.rpow_le_rpow hpos.le hsq (by linarith)
    have hinv : (1 / (1 + Ω ^ 2)) ^ (ϑ / 2) = ((1 + Ω ^ 2) ^ (ϑ / 2))⁻¹ := by
      rw [one_div, Real.inv_rpow hpos.le]
    have hsplit : (1 + ‖ω‖ ^ 2) ^ ((s + ϑ) / 2) =
        (1 + ‖ω‖ ^ 2) ^ (s / 2) * (1 + ‖ω‖ ^ 2) ^ (ϑ / 2) := by
      rw [show (s + ϑ) / 2 = s / 2 + ϑ / 2 by ring, Real.rpow_add (by positivity)]
    have hwt : (1 + ‖ω‖ ^ 2) ^ (s / 2) ≤
        (1 / (1 + Ω ^ 2)) ^ (ϑ / 2) * (1 + ‖ω‖ ^ 2) ^ ((s + ϑ) / 2) := by
      rw [hinv, hsplit, ← mul_assoc, mul_comm ((1 + Ω ^ 2) ^ (ϑ / 2))⁻¹, mul_assoc]
      have hge1 : 1 ≤ ((1 + Ω ^ 2) ^ (ϑ / 2))⁻¹ * (1 + ‖ω‖ ^ 2) ^ (ϑ / 2) := by
        rw [inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hpos _)]
        exact hpow
      calc (1 + ‖ω‖ ^ 2) ^ (s / 2)
          = (1 + ‖ω‖ ^ 2) ^ (s / 2) * 1 := (mul_one _).symm
        _ ≤ (1 + ‖ω‖ ^ 2) ^ (s / 2) *
              (((1 + Ω ^ 2) ^ (ϑ / 2))⁻¹ * (1 + ‖ω‖ ^ 2) ^ (ϑ / 2)) :=
            mul_le_mul_of_nonneg_left hge1 (Real.rpow_nonneg (by positivity) _)
    calc (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖(f : E → ℂ) ω‖
        ≤ ((1 / (1 + Ω ^ 2)) ^ (ϑ / 2) * (1 + ‖ω‖ ^ 2) ^ ((s + ϑ) / 2)) * ‖(f : E → ℂ) ω‖ :=
          mul_le_mul_of_nonneg_right hwt (norm_nonneg _)
      _ = (1 / (1 + Ω ^ 2)) ^ (ϑ / 2) *
            ((1 + ‖ω‖ ^ 2) ^ ((s + ϑ) / 2) * ‖(f : E → ℂ) ω‖) := by ring
  · rw [Complex.ofReal_zero, zero_mul, norm_zero, mul_zero]
    positivity

end CutoffAPI

/-! ### High-Frequency Equation `(4.9)` and Lemmas 4.5–4.6 (Eqs. `(4.10)`–`(4.11)`) -/

section HighFreqLemmas

/-- High-frequency equation: if `u ∈ WeightedL2 (ConfSpace N) 1` satisfies the momentum-space
electronic Schrödinger equation, its high-frequency part `v = P u` solves
`v - P T(λ) v = P T(λ) (u - P u)`. -/
theorem highFreq_eq_of_isMomentumEigenfunction {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) (Ω : ℝ) {u : WeightedL2 (ConfSpace N) 1}
    (hu : IsMomentumEigenfunction a Z hlam u) :
    highFreqCutoffL2 (ConfSpace N) 1 Ω u -
        highFreqCutoffL2 (ConfSpace N) 1 Ω
          (schrodingerIterH1 a Z hlam (highFreqCutoffL2 (ConfSpace N) 1 Ω u)) =
      highFreqCutoffL2 (ConfSpace N) 1 Ω
        (schrodingerIterH1 a Z hlam (u - highFreqCutoffL2 (ConfSpace N) 1 Ω u)) := by
  have hfix : u = schrodingerIterH1 a Z hlam u :=
    (isMomentumEigenfunction_iff_eq_iter a Z hlam u).mp hu
  rw [map_sub, map_sub, ← hfix]

/-- High-frequency $\widehat{H}^1$ contraction estimate: for `λ < 0`, `0 ≤ Ω`, and
`u ∈ WeightedL2 (ConfSpace N) 1`,
`‖P T(λ) u‖_{2,1} ≤ schrodingerH2Const N Z lam * (1 / (1 + Ω^2))^(1/2) * ‖u‖_{2,1}`. -/
theorem norm_highFreqCutoff_schrodingerIterH1_le {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) {Ω : ℝ} (hΩ : 0 ≤ Ω) (u : WeightedL2 (ConfSpace N) 1) :
    ‖highFreqCutoffL2 (ConfSpace N) 1 Ω (schrodingerIterH1 a Z hlam u)‖ ≤
      schrodingerH2Const N Z lam * (1 / (1 + Ω ^ 2)) ^ (1 / 2 : ℝ) * ‖u‖ := by
  have heq : schrodingerIterH1 a Z hlam u =
      weightedL2Mono (by norm_num : (1 : ℝ) ≤ 2) (schrodingerIterOp a Z hlam u) := by
    refine Lp.ext_iff.mpr (ae_sobolevMeasure_iff.mpr ?_)
    exact (schrodingerIterH1_coeFn_ae a Z hlam u).trans
      (weightedL2Mono_coeFn_ae (by norm_num : (1 : ℝ) ≤ 2) _).symm
  rw [heq]
  have h1 := norm_highFreqCutoffL2_H2_to_H1_le hΩ (schrodingerIterOp a Z hlam u)
  have h2 := norm_schrodingerIterOp_apply_le a Z hlam u
  calc ‖highFreqCutoffL2 (ConfSpace N) 1 Ω
          (weightedL2Mono (by norm_num : (1 : ℝ) ≤ 2) (schrodingerIterOp a Z hlam u))‖
      ≤ (1 / (1 + Ω ^ 2)) ^ (1 / 2 : ℝ) * ‖schrodingerIterOp a Z hlam u‖ := h1
    _ ≤ (1 / (1 + Ω ^ 2)) ^ (1 / 2 : ℝ) * (schrodingerH2Const N Z lam * ‖u‖) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = schrodingerH2Const N Z lam * (1 / (1 + Ω ^ 2)) ^ (1 / 2 : ℝ) * ‖u‖ := by ring

/-- High-frequency weighted $L^1$ contraction estimate: for `λ < 0`, `0 ≤ ϑ`, `ϑ < 1 - s`,
`0 ≤ Ω`, and `u ∈ X_0`,
`‖P T(λ) u‖_{1,s} ≤ schrodingerBarronConst N Z lam * (1/(1+Ω^2))^(ϑ/2) * κ(2-(s+ϑ)) * ‖u‖_{1,0}`.
The hypothesis `0 ≤ ϑ` is sharp (see `lemma4_5_counterexample_without_nonneg`). -/
theorem norm_highFreqCutoff_schrodingerIterInter_toBs_le {N K : ℕ} (a : Fin K → Vec3)
    (Z : Fin K → ℝ) {lam : ℝ} (hlam : lam < 0) {s ϑ Ω : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ < 1 - s)
    (hΩ : 0 ≤ Ω) (u : InterSpace (ConfSpace N) 0) :
    ‖(highFreqCutoffInter (ConfSpace N) s Ω
        (schrodingerIterInter a Z hlam (by linarith : s < 1) u)).toBs‖ ≤
      schrodingerBarronConst N Z lam * (1 / (1 + Ω ^ 2)) ^ (ϑ / 2) *
        kappa (2 - (s + ϑ)) * ‖u.toBs‖ := by
  have hsϑ : s + ϑ < 1 := by linarith
  have hs : s < 1 := by linarith
  have hmono : weightedL1Mono (by linarith : s ≤ s + ϑ)
      (schrodingerIterInter a Z hlam hsϑ u).toBs =
      (schrodingerIterInter a Z hlam hs u).toBs := by
    refine Lp.ext_iff.mpr (ae_barronMeasure_iff.mpr ?_)
    filter_upwards [weightedL1Mono_coeFn_ae (by linarith : s ≤ s + ϑ)
        (schrodingerIterInter a Z hlam hsϑ u).toBs,
      (schrodingerIterInter a Z hlam hsϑ u).ae_eq,
      (schrodingerIterInter a Z hlam hs u).ae_eq] with ω h1 h2 h3
    rw [h1, ← h2, schrodingerIterInter_toH1, ← schrodingerIterInter_toH1 a Z hlam hs u, h3]
  rw [highFreqCutoffInter_toBs, ← hmono]
  have h1 := norm_highFreqCutoffL1_shift_le hϑ0 hΩ (schrodingerIterInter a Z hlam hsϑ u).toBs
  have h2 := norm_schrodingerIterInter_toBs_le a Z hlam hsϑ u
  calc ‖highFreqCutoffL1 (ConfSpace N) s Ω
          (weightedL1Mono (by linarith : s ≤ s + ϑ)
            (schrodingerIterInter a Z hlam hsϑ u).toBs)‖
      ≤ (1 / (1 + Ω ^ 2)) ^ (ϑ / 2) * ‖(schrodingerIterInter a Z hlam hsϑ u).toBs‖ := h1
    _ ≤ (1 / (1 + Ω ^ 2)) ^ (ϑ / 2) *
          (schrodingerBarronConst N Z lam * kappa (2 - (s + ϑ)) * ‖u.toBs‖) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = schrodingerBarronConst N Z lam * (1 / (1 + Ω ^ 2)) ^ (ϑ / 2) *
          kappa (2 - (s + ϑ)) * ‖u.toBs‖ := by ring

end HighFreqLemmas

/-! ### Main Theorem (`(4.12)`–`(4.13)`) & Barron Corollary (`(4.14)`) -/

section MainTheorem

private theorem memLp_lowFreqPart_L1 {N : ℕ} (Ω : ℝ) (u : WeightedL2 (ConfSpace N) 1) :
    MemLp ((u - highFreqCutoffL2 (ConfSpace N) 1 Ω u : WeightedL2 (ConfSpace N) 1) :
      ConfSpace N → ℂ) 1 (barronMeasure (ConfSpace N) 0) := by
  rw [barronMeasure_zero, memLp_one_iff_integrable]
  let w : ConfSpace N → ℂ :=
    ((u - highFreqCutoffL2 (ConfSpace N) 1 Ω u : WeightedL2 (ConfSpace N) 1) : ConfSpace N → ℂ)
  have hw_l2 : MemLp w 2 volume :=
    (Lp.memLp (weightedL2ToL2 zero_le_one (u - highFreqCutoffL2 (ConfSpace N) 1 Ω u))).ae_eq
      (weightedL2ToL2_coeFn_ae zero_le_one _)
  have hB_meas : MeasurableSet (Metric.closedBall (0 : ConfSpace N) Ω) :=
    Metric.isClosed_closedBall.measurableSet
  have hB_fin : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ConfSpace N) Ω)) :=
    ⟨by simpa using measure_closedBall_lt_top (x := (0 : ConfSpace N)) (r := Ω)⟩
  have hw_on : IntegrableOn w (Metric.closedBall (0 : ConfSpace N) Ω) volume :=
    (hw_l2.restrict _).integrable one_le_two
  have hw_ind : Integrable ((Metric.closedBall (0 : ConfSpace N) Ω).indicator w) volume :=
    (integrable_indicator_iff hB_meas).mpr hw_on
  refine hw_ind.congr ?_
  filter_upwards
    [ae_sobolevMeasure_iff.mp (Lp.coeFn_sub u (highFreqCutoffL2 (ConfSpace N) 1 Ω u)),
     highFreqCutoffL2_coeFn_ae Ω u] with ω h1 h2
  by_cases hω : ω ∈ Metric.closedBall (0 : ConfSpace N) Ω
  · exact Set.indicator_of_mem hω w
  · rw [Set.indicator_of_notMem hω]
    have hgt : Ω < ‖ω‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hω
      exact hω
    change (0 : ℂ) = ((u - highFreqCutoffL2 (ConfSpace N) 1 Ω u : WeightedL2 (ConfSpace N) 1) :
      ConfSpace N → ℂ) ω
    rw [h1, Pi.sub_apply, h2, highFreqChi_def, ite_eq_left hgt.le, Complex.ofReal_one, one_mul,
      sub_self]

/-- The low-frequency part `u - P u` of any `u ∈ WeightedL2 (ConfSpace N) 1` belongs to the
intersection space `InterSpace (ConfSpace N) 0`. -/
def lowFreqPartInter {N : ℕ} (Ω : ℝ) (u : WeightedL2 (ConfSpace N) 1) :
    InterSpace (ConfSpace N) 0 where
  toH1 := u - highFreqCutoffL2 (ConfSpace N) 1 Ω u
  toBs := (memLp_lowFreqPart_L1 Ω u).toLp _
  ae_eq := EventuallyEq.symm <| ae_barronMeasure_iff.mp (memLp_lowFreqPart_L1 Ω u).coeFn_toLp

/-- The `WeightedL2 (ConfSpace N) 1` component of `lowFreqPartInter Ω u` is `u - P u`. -/
@[simp]
theorem lowFreqPartInter_toH1 {N : ℕ} (Ω : ℝ) (u : WeightedL2 (ConfSpace N) 1) :
    (lowFreqPartInter Ω u).toH1 = u - highFreqCutoffL2 (ConfSpace N) 1 Ω u := by
  rw [lowFreqPartInter]

private theorem exists_cutoff_contractive (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ Ω : ℝ, 0 < Ω ∧
      C₁ * (1 / (1 + Ω ^ 2)) ^ (1 / 2 : ℝ) ≤ 1 / 2 ∧
      C₂ * (1 / (1 + Ω ^ 2)) ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
  let M : ℝ := max 1 (max (2 * C₁) ((2 * C₂) ^ 2))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hM_ge1 : 2 * C₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM_ge2 : (2 * C₂) ^ 2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨M, hM_pos, ?_, ?_⟩
  · have h1 : M ^ 2 ≤ 1 + M ^ 2 := by linarith
    have h2 : M ≤ (1 + M ^ 2) ^ (1 / 2 : ℝ) := by
      have hsq : (M ^ 2) ^ (1 / 2 : ℝ) ≤ (1 + M ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (sq_nonneg M) h1 (by norm_num)
      have hlhs : (M ^ 2) ^ (1 / 2 : ℝ) = M := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM_pos.le,
          show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      rwa [hlhs] at hsq
    have h3 : (1 / (1 + M ^ 2)) ^ (1 / 2 : ℝ) ≤ M⁻¹ := by
      rw [one_div, Real.inv_rpow (by positivity)]
      exact inv_anti₀ hM_pos h2
    calc C₁ * (1 / (1 + M ^ 2)) ^ (1 / 2 : ℝ)
        ≤ C₁ * M⁻¹ := mul_le_mul_of_nonneg_left h3 hC₁
      _ = C₁ / M := by rw [div_eq_mul_inv]
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hM_pos zero_lt_two]
          linarith
  · have h1 : M ^ 2 ≤ 1 + M ^ 2 := by linarith
    have h2 : Real.sqrt M ≤ (1 + M ^ 2) ^ (1 / 4 : ℝ) := by
      have hsq : (M ^ 2) ^ (1 / 4 : ℝ) ≤ (1 + M ^ 2) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (sq_nonneg M) h1 (by norm_num)
      have hlhs : (M ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt M := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM_pos.le,
          show (2 : ℕ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      rwa [hlhs] at hsq
    have h3 : (1 / (1 + M ^ 2)) ^ (1 / 4 : ℝ) ≤ (Real.sqrt M)⁻¹ := by
      rw [one_div, Real.inv_rpow (by positivity)]
      exact inv_anti₀ (Real.sqrt_pos.mpr hM_pos) h2
    have hC2_le : 2 * C₂ ≤ Real.sqrt M := by
      rw [Real.le_sqrt (by linarith) hM_pos.le]
      exact hM_ge2
    calc C₂ * (1 / (1 + M ^ 2)) ^ (1 / 4 : ℝ)
        ≤ C₂ * (Real.sqrt M)⁻¹ := mul_le_mul_of_nonneg_left h3 hC₂
      _ = C₂ / Real.sqrt M := by rw [div_eq_mul_inv]
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hM_pos) zero_lt_two]
          linarith

private theorem norm_iter_apply_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) {r : ℝ} (hr : 0 ≤ r) (hA : ∀ x : X, ‖A x‖ ≤ r * ‖x‖) :
    ∀ (k : ℕ) (x : X), ‖(A ^ k) x‖ ≤ r ^ k * ‖x‖
  | 0, x => by simp
  | k + 1, x => by
    rw [pow_succ', mul_apply_eq_comp, pow_succ']
    calc ‖A ((A ^ k) x)‖
        ≤ r * ‖(A ^ k) x‖ := hA _
      _ ≤ r * (r ^ k * ‖x‖) := mul_le_mul_of_nonneg_left (norm_iter_apply_le A hr hA k x) hr
      _ = r * r ^ k * ‖x‖ := by ring

/-- Every momentum-space electronic eigenfunction `u ∈ WeightedL2 (ConfSpace N) 1` for `λ < 0`
belongs to `X_0 = \widehat{H}^1 ∩ L^1`, constructed via the high-frequency Neumann series
`v = ∑_{k=1}^∞ (P T(λ))^k (u - P u)`. -/
theorem exists_interSpace_zero_of_isMomentumEigenfunction {N K : ℕ} (a : Fin K → Vec3)
    (Z : Fin K → ℝ) {lam : ℝ} (hlam : lam < 0) {u : WeightedL2 (ConfSpace N) 1}
    (hu : IsMomentumEigenfunction a Z hlam u) :
    ∃ u₀ : InterSpace (ConfSpace N) 0, u₀.toH1 = u := by
  have hC₁ : 0 ≤ schrodingerH2Const N Z lam := schrodingerH2Const_nonneg N Z lam
  have hC₂ : 0 ≤ schrodingerBarronConst N Z lam * kappa (3 / 2) :=
    mul_nonneg (schrodingerBarronConst_nonneg N Z lam) (kappa_pos (by norm_num)).le
  obtain ⟨Ω, hΩ_pos, hΩ₁, hΩ₂⟩ := exists_cutoff_contractive _ _ hC₁ hC₂
  let A : WeightedL2 (ConfSpace N) 1 →L[ℂ] WeightedL2 (ConfSpace N) 1 :=
    (highFreqCutoffL2 (ConfSpace N) 1 Ω).comp (schrodingerIterH1 a Z hlam)
  let A₀ : InterSpace (ConfSpace N) 0 →L[ℂ] InterSpace (ConfSpace N) 0 :=
    (highFreqCutoffInter (ConfSpace N) 0 Ω).comp (schrodingerIterInter a Z hlam zero_lt_one)
  have hA_contr : ∀ x : WeightedL2 (ConfSpace N) 1, ‖A x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := fun x ↦ by
    dsimp only [A]
    rw [ContinuousLinearMap.comp_apply]
    exact (norm_highFreqCutoff_schrodingerIterH1_le a Z hlam hΩ_pos.le x).trans
      (mul_le_mul_of_nonneg_right hΩ₁ (norm_nonneg x))
  have hA₀_contr : ∀ x : InterSpace (ConfSpace N) 0, ‖A₀ x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := fun x ↦ by
    rw [InterSpace.norm_def, InterSpace.norm_def]
    have hH1 : ‖(A₀ x).toH1‖ ≤ (1 / 2 : ℝ) * ‖x.toH1‖ := by
      dsimp only [A₀]
      rw [ContinuousLinearMap.comp_apply, highFreqCutoffInter_toH1, schrodingerIterInter_toH1]
      exact hA_contr x.toH1
    have hBs : ‖(A₀ x).toBs‖ ≤ (1 / 2 : ℝ) * ‖x.toBs‖ := by
      have h45 := norm_highFreqCutoff_schrodingerIterInter_toBs_le a Z hlam
        (s := 0) (ϑ := 1 / 2) (by norm_num) (by norm_num) hΩ_pos.le x
      have hexp1 : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
      have hexp2 : (2 : ℝ) - (0 + 1 / 2) = 3 / 2 := by norm_num
      rw [hexp1, hexp2] at h45
      calc ‖(A₀ x).toBs‖
          ≤ schrodingerBarronConst N Z lam * (1 / (1 + Ω ^ 2)) ^ (1 / 4 : ℝ) *
              kappa (3 / 2) * ‖x.toBs‖ := h45
        _ = (schrodingerBarronConst N Z lam * kappa (3 / 2) *
              (1 / (1 + Ω ^ 2)) ^ (1 / 4 : ℝ)) * ‖x.toBs‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖x.toBs‖ := mul_le_mul_of_nonneg_right hΩ₂ (norm_nonneg _)
    linarith
  let w₀ : InterSpace (ConfSpace N) 0 := lowFreqPartInter Ω u
  have hsum : Summable (fun k : ℕ ↦ (A₀ ^ (k + 1)) w₀) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * ‖w₀‖) ?_
      (fun k ↦ norm_iter_apply_le A₀ (by norm_num) hA₀_contr (k + 1) w₀)
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact ((hgeom.mul_left (1 / 2 : ℝ)).mul_right ‖w₀‖).congr fun k ↦ by
      rw [pow_succ']
  let vstar : InterSpace (ConfSpace N) 0 := ∑' k : ℕ, (A₀ ^ (k + 1)) w₀
  have hvstar_eq : vstar - A₀ vstar = A₀ w₀ := by
    have hA₀_sum : A₀ vstar = ∑' k : ℕ, (A₀ ^ (k + 2)) w₀ := by
      dsimp only [vstar]
      rw [A₀.map_tsum hsum]
      refine tsum_congr fun k ↦ ?_
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ' A₀ (k + 1), mul_apply_eq_comp]
    have hshift : vstar = A₀ w₀ + ∑' k : ℕ, (A₀ ^ (k + 2)) w₀ := by
      dsimp only [vstar]
      rw [hsum.tsum_eq_zero_add]
      simp only [zero_add, pow_one]
    rw [hA₀_sum, hshift, add_sub_cancel_right]
  have hproj : vstar.toH1 - A vstar.toH1 = A w₀.toH1 := by
    have h1 := congrArg (InterSpace.toH1CLM (E := ConfSpace N) (s := 0)) hvstar_eq
    simpa only [map_sub, InterSpace.toH1CLM_apply, A₀, A, ContinuousLinearMap.comp_apply,
      highFreqCutoffInter_toH1, schrodingerIterInter_toH1] using h1
  let v : WeightedL2 (ConfSpace N) 1 := highFreqCutoffL2 (ConfSpace N) 1 Ω u
  have hv_eq : v - A v = A w₀.toH1 := by
    simpa only [v, A, w₀, lowFreqPartInter_toH1, ContinuousLinearMap.comp_apply] using
      highFreq_eq_of_isMomentumEigenfunction a Z hlam Ω hu
  have hv_eq_vstar : v = vstar.toH1 := by
    have hdiff : v - vstar.toH1 = A (v - vstar.toH1) := by
      rw [map_sub]
      have hsub : (v - A v) - (vstar.toH1 - A vstar.toH1) = 0 := by
        rw [hv_eq, hproj, sub_self]
      have heq : (v - vstar.toH1) - (A v - A vstar.toH1) = 0 := by
        rw [← hsub]
        abel
      exact sub_eq_zero.mp heq
    have hle : ‖v - vstar.toH1‖ ≤ (1 / 2 : ℝ) * ‖v - vstar.toH1‖ := by
      calc ‖v - vstar.toH1‖ = ‖A (v - vstar.toH1)‖ := congrArg norm hdiff
        _ ≤ (1 / 2 : ℝ) * ‖v - vstar.toH1‖ := hA_contr _
    have h0 : ‖v - vstar.toH1‖ = 0 := by linarith [norm_nonneg (v - vstar.toH1)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  refine ⟨vstar + w₀, ?_⟩
  rw [InterSpace.toH1_add, ← hv_eq_vstar]
  change highFreqCutoffL2 (ConfSpace N) 1 Ω u + (u - highFreqCutoffL2 (ConfSpace N) 1 Ω u) = u
  abel

/-- Momentum-space Barron regularity: every solution `u ∈ WeightedL2 (ConfSpace N) 1` of the
electronic Schrödinger equation in momentum representation for `λ < 0` lies in
`X_s = \widehat{H}^1 ∩ B_s` for all `s < 1`, with the weighted $L^1$ bound
`‖u‖_{1,s} ≤ schrodingerBarronConst N Z lam * kappa (2 - s) * ∫ ω, ‖u ω‖`. -/
theorem main_theorem_momentum_regularity {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) {u : WeightedL2 (ConfSpace N) 1}
    (hu : IsMomentumEigenfunction a Z hlam u) {s : ℝ} (hs : s < 1) :
    ∃ us : InterSpace (ConfSpace N) s,
      us.toH1 = u ∧
        ‖us.toBs‖ ≤ schrodingerBarronConst N Z lam * kappa (2 - s) *
          ∫ ω : ConfSpace N, ‖(u : ConfSpace N → ℂ) ω‖ := by
  obtain ⟨u₀, hu₀⟩ := exists_interSpace_zero_of_isMomentumEigenfunction a Z hlam hu
  let us : InterSpace (ConfSpace N) s := schrodingerIterInter a Z hlam hs u₀
  have hus_h1 : us.toH1 = u := by
    dsimp only [us]
    rw [schrodingerIterInter_toH1, hu₀]
    exact ((isMomentumEigenfunction_iff_eq_iter a Z hlam u).mp hu).symm
  have hnorm0 : ‖u₀.toBs‖ = ∫ ω : ConfSpace N, ‖(u : ConfSpace N → ℂ) ω‖ := by
    rw [weightedL1_norm_eq_integral_raw]
    refine integral_congr_ae ?_
    filter_upwards [u₀.ae_eq] with ω hω
    rw [zero_div, Real.rpow_zero, one_mul, ← hω, hu₀]
  refine ⟨us, hus_h1, ?_⟩
  rw [← hnorm0]
  exact norm_schrodingerIterInter_toBs_le a Z hlam hs u₀

/-- Momentum-space Barron regularity with explicit `(1 - s)⁻¹` bound: for `λ < 0` and
`0 ≤ s < 1`, `kappa (2 - s) ≤ 2 / (1 - s)` and
`‖u‖_{1,s} ≤ schrodingerBarronConst N Z lam * (2 / (1 - s)) * ∫ ω, ‖u ω‖`. -/
theorem main_theorem_momentum_regularity_explicit {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) {u : WeightedL2 (ConfSpace N) 1}
    (hu : IsMomentumEigenfunction a Z hlam u) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ us : InterSpace (ConfSpace N) s,
      us.toH1 = u ∧
        ‖us.toBs‖ ≤ schrodingerBarronConst N Z lam * kappa (2 - s) *
          ∫ ω : ConfSpace N, ‖(u : ConfSpace N → ℂ) ω‖ ∧
        kappa (2 - s) ≤ 2 / (1 - s) ∧
        ‖us.toBs‖ ≤ schrodingerBarronConst N Z lam * (2 / (1 - s)) *
          ∫ ω : ConfSpace N, ‖(u : ConfSpace N → ℂ) ω‖ := by
  obtain ⟨us, hus_h1, hbound⟩ := main_theorem_momentum_regularity a Z hlam hu hs1
  have hkap : kappa (2 - s) ≤ 2 / (1 - s) := kappa_two_sub_le hs0 hs1
  have hint_nn : 0 ≤ ∫ ω : ConfSpace N, ‖(u : ConfSpace N → ℂ) ω‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hexpl : ‖us.toBs‖ ≤ schrodingerBarronConst N Z lam * (2 / (1 - s)) *
      ∫ ω : ConfSpace N, ‖(u : ConfSpace N → ℂ) ω‖ :=
    hbound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hkap (schrodingerBarronConst_nonneg N Z lam)) hint_nn)
  exact ⟨us, hus_h1, hbound, hkap, hexpl⟩

/-- Integral-form momentum-space Barron regularity: for any solution
`u ∈ WeightedL2 (ConfSpace N) 1` of the momentum-space electronic Schrödinger equation with
`λ < 0` and any `s < 1`, `(1 + ‖ω‖^2)^(s/2) * ‖u ω‖` is integrable and bounded by
`schrodingerBarronConst N Z lam * kappa (2 - s) * ∫ ω, ‖u ω‖`. -/
theorem main_theorem_barron_norm_bound {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) {u : WeightedL2 (ConfSpace N) 1}
    (hu : IsMomentumEigenfunction a Z hlam u) {s : ℝ} (hs : s < 1) :
    Integrable (fun ω : ConfSpace N ↦ (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖(u : ConfSpace N → ℂ) ω‖)
        volume ∧
      ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖(u : ConfSpace N → ℂ) ω‖ ≤
        schrodingerBarronConst N Z lam * kappa (2 - s) *
          ∫ ω : ConfSpace N, ‖(u : ConfSpace N → ℂ) ω‖ := by
  obtain ⟨us, hus_h1, hbound⟩ := main_theorem_momentum_regularity a Z hlam hu hs
  have hae : (us.toBs : ConfSpace N → ℂ) =ᵐ[volume] (u : ConfSpace N → ℂ) := by
    rw [← hus_h1]
    exact us.ae_eq.symm
  have hint : Integrable
      (fun ω : ConfSpace N ↦ (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖(u : ConfSpace N → ℂ) ω‖) volume := by
    refine ((memLp_one_barronMeasure_iff.mp (Lp.memLp us.toBs)).2).congr ?_
    filter_upwards [hae] with ω hω
    rw [barronWeight_def, hω]
  have heq : ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖(u : ConfSpace N → ℂ) ω‖ =
      ‖us.toBs‖ := by
    rw [weightedL1_norm_eq_integral_raw]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [hω]
  exact ⟨hint, heq.le.trans hbound⟩

/-- Position-space spectral Barron regularity: if `u ∈ WeightedL2 (ConfSpace N) 1` has inverse
`L²` Fourier transform `ψ` solving the weak electronic Schrödinger equation for `λ < 0`, then for
every `0 ≤ s < 1`, `ψ` agrees almost everywhere with `v : BarronSpace (ConfSpace N) s hs0` whose
Barron norm satisfies the explicit `κ(2 - s)` and `2 / (1 - s)` bounds. -/
theorem main_theorem_barron_regularity {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) (u : WeightedL2 (ConfSpace N) 1)
    (hψ : IsWeakElectronicEigenfunction a Z lam
      ((unitaryFourierL2 (ConfSpace N)).symm (weightedL2ToL2 zero_le_one u) : ConfSpace N → ℂ))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ v : BarronSpace (ConfSpace N) s hs0,
      (v : ConfSpace N → ℂ) =ᵐ[volume]
        ((unitaryFourierL2 (ConfSpace N)).symm (weightedL2ToL2 zero_le_one u) : ConfSpace N → ℂ) ∧
      (v.hat : ConfSpace N → ℂ) =ᵐ[volume] (u : ConfSpace N → ℂ) ∧
      ‖v‖ ≤ schrodingerBarronConst N Z lam * kappa (2 - s) *
        ∫ ω : ConfSpace N, ‖(u : ConfSpace N → ℂ) ω‖ ∧
      ‖v‖ ≤ schrodingerBarronConst N Z lam * (2 / (1 - s)) *
        ∫ ω : ConfSpace N, ‖(u : ConfSpace N → ℂ) ω‖ := by
  have hu : IsMomentumEigenfunction a Z hlam u :=
    (isWeakElectronicEigenfunction_iff_isMomentumEigenfunction a Z hlam u).mp hψ
  obtain ⟨us, hus_h1, hbound, _, hexpl⟩ :=
    main_theorem_momentum_regularity_explicit a Z hlam hu hs0 hs1
  let v : BarronSpace (ConfSpace N) s hs0 :=
    (barronSpaceEquivWeightedL1 (ConfSpace N) hs0).symm us.toBs
  have hv_hat_eq : v.hat = us.toBs := by
    have h := (barronSpaceEquivWeightedL1 (ConfSpace N) hs0).apply_symm_apply us.toBs
    simpa only [barronSpaceEquivWeightedL1_apply] using h
  have hv_hat_ae : (v.hat : ConfSpace N → ℂ) =ᵐ[volume] (u : ConfSpace N → ℂ) := by
    rw [hv_hat_eq, ← hus_h1]
    exact us.ae_eq.symm
  have hv_hat_l1 : Integrable (v.hat : ConfSpace N → ℂ) volume :=
    weightedL1_integrable_of_nonneg hs0 v.hat
  have hv_hat_l2 : MemLp (v.hat : ConfSpace N → ℂ) 2 volume :=
    (Lp.memLp (weightedL2ToL2 zero_le_one u)).ae_eq
      ((weightedL2ToL2_coeFn_ae zero_le_one u).trans hv_hat_ae.symm)
  have htoLp_eq : hv_hat_l2.toLp (v.hat : ConfSpace N → ℂ) = weightedL2ToL2 zero_le_one u :=
    Lp.ext_iff.mpr (hv_hat_l2.coeFn_toLp.trans
      (hv_hat_ae.trans (weightedL2ToL2_coeFn_ae zero_le_one u).symm))
  have hv_ae : (v : ConfSpace N → ℂ) =ᵐ[volume]
      ((unitaryFourierL2 (ConfSpace N)).symm (weightedL2ToL2 zero_le_one u) : ConfSpace N → ℂ) := by
    rw [← htoLp_eq]
    filter_upwards [unitaryFourierL2_symm_eq_unitaryFourierInv_ae hv_hat_l1 hv_hat_l2] with x hx
    exact (v.eq_unitaryFourierInv x).trans hx.symm
  have hv_norm : ‖v‖ = ‖us.toBs‖ := by
    rw [BarronSpace.norm_eq_hat v, hv_hat_eq]
  refine ⟨v, hv_ae, hv_hat_ae, ?_, ?_⟩
  · rwa [hv_norm]
  · rwa [hv_norm]

end MainTheorem

end Papers.arxiv_2502_17950
