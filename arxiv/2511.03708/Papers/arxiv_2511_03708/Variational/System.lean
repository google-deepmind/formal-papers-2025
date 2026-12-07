module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03708.Variational.Structure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Nonlinear System Equivalence, Unique Minimizer, and Exponent Control

Reduces the variational problem over `marginKnowledgeSet d β` to a univariate-envelope recursion
and establishes uniqueness and sharp quantitative bounds on the optimal exponent `optExpStd`:

1. Univariate concave envelope `phiM` and its unique strictly convex minimizer `gammaStar` on
   `gammaInterval d β`, with exact derivative-threshold characterizations, antitonicity, and
   difference-quotient bounds.
2. Recursive trajectory `sysSeq`, strict monotonicity in `u₁`, uniqueness of the optimal grid
   `optGridStd`, equivalence with the nonlinear system (`prop_equiv_variational`), and the
   canonical optimal rate/margin sequences `optGammaSeq` and `optAlphaSeq`.
3. Inverse-power geometric sum `invGeomSum`, parameterized lower bound
   (`lemma_u1_lb_strengthen`), explicit upper bound (`lem_u1_upper_bound`), two-sided exponent
   control (`prop_optexp_control`), and consecutive grid-gap ratio bounds (`lemma_delta_ratio`).

## Main declarations

- `Papers.arxiv_2511_03708.phiM`, `Papers.arxiv_2511_03708.gammaStar`,
  `Papers.arxiv_2511_03708.gammaStar_eq_gMax_iff`,
  `Papers.arxiv_2511_03708.gammaStar_eq_gMin_iff`,
  `Papers.arxiv_2511_03708.antitone_gammaStar`, `Papers.arxiv_2511_03708.strictMono_phiM`
- `Papers.arxiv_2511_03708.sysSeq`, `Papers.arxiv_2511_03708.optGridStd`,
  `Papers.arxiv_2511_03708.optGammaSeq`, `Papers.arxiv_2511_03708.optAlphaSeq`,
  `Papers.arxiv_2511_03708.prop_equiv_variational`
- `Papers.arxiv_2511_03708.invGeomSum`, `Papers.arxiv_2511_03708.lemma_u1_lb_strengthen`,
  `Papers.arxiv_2511_03708.lem_u1_upper_bound`,
  `Papers.arxiv_2511_03708.prop_optexp_control`,
  `Papers.arxiv_2511_03708.optGridGap`, `Papers.arxiv_2511_03708.lemma_delta_ratio`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):

- Section 3.4: order-wise lower and upper bounds on `ψ_M^\star`.
- Section 4.5: nonlinear system characterization of `u^\star`.
- Appendix B.2:
  monotonicity of `{γ_i}`, bounds on `u_1`, and ratio bounds on `Δ_{M-1} / Δ_{M-2}`.

## Formalization Notes

None.
-/

public section

open Optimization Real Set
open scoped BigOperators ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2511_03708

/-! ### Univariate envelope `phiM` and unique minimizer `gammaStar` -/

section EnvelopeAndGammaStar

/-- Strict inequality `gMin d β < gMax d β` for all `1 ≤ d` and `0 < β`. -/
theorem gMin_lt_gMax_of_pos {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) :
    gMin d β < gMax d β := by
  rw [gMin_def, gMax_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- `gammaInterval d β` is contained in `(0, 1)` for `1 ≤ d` and `0 < β`. -/
theorem gammaInterval_subset_Ioo {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) :
    gammaInterval d β ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro g hg
  rw [gammaInterval_def] at hg
  exact ⟨lt_of_lt_of_le (gMin_pos hd hβ0) hg.1, lt_of_le_of_lt hg.2 (gMax_lt_one hd hβ0)⟩

/-- Univariate envelope `φ_M(x) = inf_{γ ∈ [γ_min, γ_max]} (γ x + h_M(γ))`. -/
noncomputable def phiM (d M : ℕ) (β x : ℝ) : ℝ :=
  sInf ((fun g ↦ g * x + hFun M g) '' gammaInterval d β)

/-- Definitional formula for `phiM`. -/
theorem phiM_def (d M : ℕ) (β x : ℝ) :
    phiM d M β x = sInf ((fun g ↦ g * x + hFun M g) '' gammaInterval d β) := by rfl

/-- Equivalence of `phiM` with the infimum over `α ∈ [0, d / β]`. -/
theorem phiM_eq_sInf_Icc {d M : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) (x : ℝ) :
    phiM d M β x = sInf ((fun α : ℝ≥0∞ ↦ batchGamma d β α * x + oracleExponent d M β α) ''
      Set.Icc 0 (ENNReal.ofReal ((d : ℝ) / β))) := by
  rw [phiM_def]
  congr 1
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hle := alphaOfGamma_le hd hβ0 hg
    have hne : alphaOfGamma d β g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    refine ⟨alphaOfGamma d β g, ⟨zero_le, hle⟩, ?_⟩
    rw [oracleExponent_def, ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
      batchGamma_alphaOfGamma hd hβ0 hg]
  · rintro ⟨α, ⟨_, hle⟩, rfl⟩
    have hne : α ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    refine ⟨batchGamma d β α, batchGamma_mem_gammaInterval hd hβ0 hle, ?_⟩
    rw [oracleExponent_def, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]

/-- Unique minimizer `γ*(x) = argmin_{γ ∈ [γ_min, γ_max]} (γ x + h_M(γ))`. -/
noncomputable def gammaStar (d M : ℕ) (β x : ℝ) : ℝ :=
  @dite _ (∃ g ∈ gammaInterval d β,
      IsMinOn (fun γ ↦ γ * x + hFun M γ) (gammaInterval d β) g)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ gMax d β)

/-- Definitional formula for `gammaStar`. -/
theorem gammaStar_def (d M : ℕ) (β x : ℝ) :
    gammaStar d M β x =
      @dite _ (∃ g ∈ gammaInterval d β,
          IsMinOn (fun γ ↦ γ * x + hFun M γ) (gammaInterval d β) g)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ gMax d β) := by rfl

private lemma strictConvexOn_linear_add_hFun {M : ℕ} (hM : 2 ≤ M) (x : ℝ) :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun g ↦ g * x + hFun M g) := by
  have hsc := strictConvexOn_hFun hM
  refine ⟨convex_Ioo 0 1, fun a ha b hb hab u v hu hv huv ↦ ?_⟩
  have h1 := hsc.2 ha hb hab hu hv huv
  simp only [smul_eq_mul] at h1 ⊢
  linarith [show (u * a + v * b) * x = u * (a * x) + v * (b * x) by ring]

private lemma hasDerivAt_linear_add_hFun {M : ℕ} (hM : 1 ≤ M) (x : ℝ) {g : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g < 1) :
    HasDerivAt (fun γ ↦ γ * x + hFun M γ) (x + hFunDeriv M g) g := by
  have h1 : HasDerivAt (fun γ : ℝ ↦ γ * x) x g := by
    simpa using (hasDerivAt_id g).mul_const x
  exact h1.add (hasDerivAt_hFun hM hg0 hg1)

private lemma exists_isMinOn_gammaInterval {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (x : ℝ) :
    ∃ g ∈ gammaInterval d β,
      IsMinOn (fun γ ↦ γ * x + hFun M γ) (gammaInterval d β) g := by
  have hne : (gammaInterval d β).Nonempty := by
    rw [gammaInterval_def]
    exact Set.nonempty_Icc.mpr (gMin_lt_gMax_of_pos hd hβ0).le
  have hcomp : IsCompact (gammaInterval d β) := by
    rw [gammaInterval_def]; exact isCompact_Icc
  have hcont : ContinuousOn (fun γ ↦ γ * x + hFun M γ) (gammaInterval d β) := by
    intro g hg
    have hIoo := gammaInterval_subset_Ioo hd hβ0 hg
    exact (hasDerivAt_linear_add_hFun hM x hIoo.1.le hIoo.2).continuousAt.continuousWithinAt
  exact hcomp.exists_isMinOn hne hcont

/-- `gammaStar d M β x` lies in `gammaInterval d β`. -/
theorem gammaStar_mem_gammaInterval {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    (x : ℝ) :
    gammaStar d M β x ∈ gammaInterval d β := by
  have hex := exists_isMinOn_gammaInterval hd hM hβ0 x
  rw [gammaStar_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).1

/-- `gammaStar d M β x` minimizes `γ ↦ γ * x + hFun M γ` on `gammaInterval d β`. -/
theorem isMinOn_gammaStar {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β) (x : ℝ) :
    IsMinOn (fun γ ↦ γ * x + hFun M γ) (gammaInterval d β) (gammaStar d M β x) := by
  have hex := exists_isMinOn_gammaInterval hd hM hβ0 x
  rw [gammaStar_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).2

/-- `phiM d M β x` is attained at `gammaStar d M β x`. -/
theorem phiM_eq_eval_gammaStar {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    (x : ℝ) :
    phiM d M β x = gammaStar d M β x * x + hFun M (gammaStar d M β x) := by
  rw [phiM_def]
  have hmem := gammaStar_mem_gammaInterval hd hM hβ0 x
  have hmin := isMinOn_gammaStar hd hM hβ0 x
  have hbdd : BddBelow ((fun g ↦ g * x + hFun M g) '' gammaInterval d β) :=
    ⟨_, by rintro _ ⟨g, hg, rfl⟩; exact hmin hg⟩
  refine le_antisymm (csInf_le hbdd ⟨_, hmem, rfl⟩)
    (le_csInf ⟨_, _, hmem, rfl⟩ ?_)
  rintro _ ⟨g, hg, rfl⟩
  exact hmin hg

/-- Lower bound `phiM d M β x ≤ g * x + hFun M g` for every `g ∈ gammaInterval d β`. -/
theorem phiM_le_of_mem_gammaInterval {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    (x : ℝ) {g : ℝ} (hg : g ∈ gammaInterval d β) :
    phiM d M β x ≤ g * x + hFun M g := by
  rw [phiM_eq_eval_gammaStar hd hM hβ0 x]
  exact isMinOn_gammaStar hd hM hβ0 x hg

/-- Strict uniqueness of `gammaStar`: any `g ∈ gammaInterval d β` with `g ≠ gammaStar d M β x`
gives a strictly larger objective value (`2 ≤ M`). -/
theorem lt_eval_of_ne_gammaStar {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    (x : ℝ) {g : ℝ} (hg : g ∈ gammaInterval d β) (hne : g ≠ gammaStar d M β x) :
    phiM d M β x < g * x + hFun M g := by
  have hM1 : 1 ≤ M := by omega
  have hle := phiM_le_of_mem_gammaInterval hd hM1 hβ0 x hg
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  set g₀ := gammaStar d M β x
  have hg₀ : g₀ ∈ gammaInterval d β := gammaStar_mem_gammaInterval hd hM1 hβ0 x
  have hsc := strictConvexOn_linear_add_hFun hM x
  have hmid_mem : (1 / 2 : ℝ) • g + (1 / 2 : ℝ) • g₀ ∈ gammaInterval d β := by
    rw [gammaInterval_def] at hg hg₀ ⊢
    exact (convex_Icc _ _) hg hg₀ (by norm_num) (by norm_num) (by norm_num)
  have hlt := hsc.2 (gammaInterval_subset_Ioo hd hβ0 hg)
    (gammaInterval_subset_Ioo hd hβ0 hg₀) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hge := phiM_le_of_mem_gammaInterval hd hM1 hβ0 x hmid_mem
  have heval := phiM_eq_eval_gammaStar hd hM1 hβ0 x
  simp only [smul_eq_mul] at hlt hge
  linarith

/-- Any minimizer of `γ ↦ γ * x + hFun M γ` on `gammaInterval d β` equals `gammaStar d M β x`. -/
theorem eq_gammaStar_of_isMinOn {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {x g : ℝ} (hg : g ∈ gammaInterval d β)
    (hmin : IsMinOn (fun γ ↦ γ * x + hFun M γ) (gammaInterval d β) g) :
    g = gammaStar d M β x := by
  have hM1 : 1 ≤ M := by omega
  by_contra hne
  have hlt := lt_eval_of_ne_gammaStar hd hM hβ0 x hg hne
  have hle : g * x + hFun M g ≤ gammaStar d M β x * x + hFun M (gammaStar d M β x) :=
    hmin (gammaStar_mem_gammaInterval hd hM1 hβ0 x)
  rw [← phiM_eq_eval_gammaStar hd hM1 hβ0 x] at hle
  linarith

/-- Any `g ∈ gammaInterval d β` attaining `phiM d M β x` equals `gammaStar d M β x`. -/
theorem eq_gammaStar_of_eval_eq_phiM {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {x g : ℝ} (hg : g ∈ gammaInterval d β) (heq : g * x + hFun M g = phiM d M β x) :
    g = gammaStar d M β x := by
  by_contra hne
  linarith [lt_eval_of_ne_gammaStar hd hM hβ0 x hg hne]

private lemma deriv_nonneg_of_isMinOn_Icc_lt_right {f : ℝ → ℝ} {a b c f' : ℝ}
    (hc : c ∈ Set.Icc a b) (hlt : c < b) (hderiv : HasDerivAt f f' c)
    (hmin : IsMinOn f (Set.Icc a b) c) :
    0 ≤ f' := by
  by_contra hneg
  push Not at hneg
  have hev := (hderiv.tendsto_slope_zero_right.eventually (isOpen_Iio.mem_nhds hneg))
  rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨ε, hε_pos, hsub⟩ := hev
  let δ := min (ε / 2) ((b - c) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr hlt))
  have hδ_mem : δ ∈ Metric.ball (0 : ℝ) ε ∩ Set.Ioi 0 := by
    refine ⟨?_, hδ_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have hcδ_mem : c + δ ∈ Set.Icc a b :=
    ⟨by linarith [hc.1], by linarith [min_le_right (ε / 2) ((b - c) / 2)]⟩
  have hsl : δ⁻¹ * (f (c + δ) - f c) < 0 := by simpa [smul_eq_mul] using hsub hδ_mem
  have hge : 0 ≤ f (c + δ) - f c := sub_nonneg.mpr (hmin hcδ_mem)
  linarith [mul_nonneg (inv_nonneg.mpr hδ_pos.le) hge]

private lemma deriv_nonpos_of_isMinOn_Icc_gt_left {f : ℝ → ℝ} {a b c f' : ℝ}
    (hc : c ∈ Set.Icc a b) (hgt : a < c) (hderiv : HasDerivAt f f' c)
    (hmin : IsMinOn f (Set.Icc a b) c) :
    f' ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hev := (hderiv.tendsto_slope_zero_left.eventually (isOpen_Ioi.mem_nhds hpos))
  rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨ε, hε_pos, hsub⟩ := hev
  let δ := -(min (ε / 2) ((c - a) / 2))
  have hm_pos : 0 < min (ε / 2) ((c - a) / 2) :=
    lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr hgt))
  have hδ_neg : δ < 0 := neg_lt_zero.mpr hm_pos
  have hδ_mem : δ ∈ Metric.ball (0 : ℝ) ε ∩ Set.Iio 0 := by
    refine ⟨?_, hδ_neg⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hδ_neg]
    dsimp [δ]
    rw [neg_neg]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have hcδ_mem : c + δ ∈ Set.Icc a b := by
    dsimp [δ]
    exact ⟨by linarith [min_le_right (ε / 2) ((c - a) / 2)], by linarith [hc.2]⟩
  have hsl : 0 < δ⁻¹ * (f (c + δ) - f c) := by simpa [smul_eq_mul] using hsub hδ_mem
  have hge : 0 ≤ f (c + δ) - f c := sub_nonneg.mpr (hmin hcδ_mem)
  have hle0 : δ⁻¹ * (f (c + δ) - f c) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hδ_neg.le) hge
  linarith

/-- Upper-endpoint threshold characterization: `gammaStar d M β x = gMax d β` iff
`x ≤ -hFunDeriv M (gMax d β)`. -/
theorem gammaStar_eq_gMax_iff {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    (x : ℝ) :
    gammaStar d M β x = gMax d β ↔ x ≤ -hFunDeriv M (gMax d β) := by
  have hM1 : 1 ≤ M := by omega
  have hlt := gMin_lt_gMax_of_pos hd hβ0
  have hgmax_mem : gMax d β ∈ gammaInterval d β := by
    rw [gammaInterval_def]; exact ⟨hlt.le, le_rfl⟩
  have hgmax_Ioo := gammaInterval_subset_Ioo hd hβ0 hgmax_mem
  constructor
  · intro heq
    have hmin := isMinOn_gammaStar hd hM1 hβ0 x
    rw [heq, gammaInterval_def] at hmin
    have hle := deriv_nonpos_of_isMinOn_Icc_gt_left ⟨hlt.le, le_rfl⟩ hlt
      (hasDerivAt_linear_add_hFun hM1 x hgmax_Ioo.1.le hgmax_Ioo.2) hmin
    linarith
  · intro hx
    refine (eq_gammaStar_of_isMinOn hd hM hβ0 hgmax_mem ?_).symm
    have hanti : AntitoneOn (fun γ ↦ γ * x + hFun M γ) (gammaInterval d β) := by
      rw [gammaInterval_def]
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · intro g hg
        have hI := gammaInterval_subset_Ioo hd hβ0 (by rwa [gammaInterval_def])
        exact (hasDerivAt_linear_add_hFun hM1 x hI.1.le hI.2).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        intro g hg
        have hI := gammaInterval_subset_Ioo hd hβ0
          (by rw [gammaInterval_def]; exact ⟨hg.1.le, hg.2.le⟩)
        exact (hasDerivAt_linear_add_hFun hM1 x hI.1.le hI.2)
          |>.differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro g hg
        have hI := gammaInterval_subset_Ioo hd hβ0
          (by rw [gammaInterval_def]; exact ⟨hg.1.le, hg.2.le⟩)
        rw [(hasDerivAt_linear_add_hFun hM1 x hI.1.le hI.2).deriv]
        have hmono := strictMono_hFunDeriv hM hI hgmax_Ioo hg.2
        linarith
    intro g hg
    have hg_le : g ≤ gMax d β := by rw [gammaInterval_def] at hg; exact hg.2
    exact hanti hg hgmax_mem hg_le

/-- Lower-endpoint threshold characterization: `gammaStar d M β x = gMin d β` iff
`-hFunDeriv M (gMin d β) ≤ x`. -/
theorem gammaStar_eq_gMin_iff {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    (x : ℝ) :
    gammaStar d M β x = gMin d β ↔ -hFunDeriv M (gMin d β) ≤ x := by
  have hM1 : 1 ≤ M := by omega
  have hlt := gMin_lt_gMax_of_pos hd hβ0
  have hgmin_mem : gMin d β ∈ gammaInterval d β := by
    rw [gammaInterval_def]; exact ⟨le_rfl, hlt.le⟩
  have hgmin_Ioo := gammaInterval_subset_Ioo hd hβ0 hgmin_mem
  constructor
  · intro heq
    have hmin := isMinOn_gammaStar hd hM1 hβ0 x
    rw [heq, gammaInterval_def] at hmin
    have hge := deriv_nonneg_of_isMinOn_Icc_lt_right ⟨le_rfl, hlt.le⟩ hlt
      (hasDerivAt_linear_add_hFun hM1 x hgmin_Ioo.1.le hgmin_Ioo.2) hmin
    linarith
  · intro hx
    refine (eq_gammaStar_of_isMinOn hd hM hβ0 hgmin_mem ?_).symm
    have hmono : MonotoneOn (fun γ ↦ γ * x + hFun M γ) (gammaInterval d β) := by
      rw [gammaInterval_def]
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro g hg
        have hI := gammaInterval_subset_Ioo hd hβ0 (by rwa [gammaInterval_def])
        exact (hasDerivAt_linear_add_hFun hM1 x hI.1.le hI.2).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        intro g hg
        have hI := gammaInterval_subset_Ioo hd hβ0
          (by rw [gammaInterval_def]; exact ⟨hg.1.le, hg.2.le⟩)
        exact (hasDerivAt_linear_add_hFun hM1 x hI.1.le hI.2)
          |>.differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro g hg
        have hI := gammaInterval_subset_Ioo hd hβ0
          (by rw [gammaInterval_def]; exact ⟨hg.1.le, hg.2.le⟩)
        rw [(hasDerivAt_linear_add_hFun hM1 x hI.1.le hI.2).deriv]
        have hm := strictMono_hFunDeriv hM hgmin_Ioo hI hg.1
        linarith
    intro g hg
    have hg_ge : gMin d β ≤ g := by rw [gammaInterval_def] at hg; exact hg.1
    exact hmono hgmin_mem hg hg_ge

/-- Right-side derivative inequality when `gammaStar d M β x < gMax d β`. -/
theorem neg_hFunDeriv_le_of_gammaStar_lt_gMax {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) {x : ℝ} (hlt : gammaStar d M β x < gMax d β) :
    -hFunDeriv M (gammaStar d M β x) ≤ x := by
  have hmem := gammaStar_mem_gammaInterval hd hM hβ0 x
  have hIoo := gammaInterval_subset_Ioo hd hβ0 hmem
  have hmin := isMinOn_gammaStar hd hM hβ0 x
  rw [gammaInterval_def] at hmem hmin
  have hge := deriv_nonneg_of_isMinOn_Icc_lt_right hmem hlt
    (hasDerivAt_linear_add_hFun hM x hIoo.1.le hIoo.2) hmin
  linarith

/-- Left-side derivative inequality when `gMin d β < gammaStar d M β x`. -/
theorem le_neg_hFunDeriv_of_gMin_lt_gammaStar {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) {x : ℝ} (hgt : gMin d β < gammaStar d M β x) :
    x ≤ -hFunDeriv M (gammaStar d M β x) := by
  have hmem := gammaStar_mem_gammaInterval hd hM hβ0 x
  have hIoo := gammaInterval_subset_Ioo hd hβ0 hmem
  have hmin := isMinOn_gammaStar hd hM hβ0 x
  rw [gammaInterval_def] at hmem hmin
  have hle := deriv_nonpos_of_isMinOn_Icc_gt_left hmem hgt
    (hasDerivAt_linear_add_hFun hM x hIoo.1.le hIoo.2) hmin
  linarith

/-- Interior stationary equation `-hFunDeriv M (gammaStar d M β x) = x` when
`gMin d β < gammaStar d M β x < gMax d β`. -/
theorem neg_hFunDeriv_gammaStar_eq {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {x : ℝ} (hgt : gMin d β < gammaStar d M β x) (hlt : gammaStar d M β x < gMax d β) :
    -hFunDeriv M (gammaStar d M β x) = x :=
  le_antisymm (neg_hFunDeriv_le_of_gammaStar_lt_gMax hd hM hβ0 hlt)
    (le_neg_hFunDeriv_of_gMin_lt_gammaStar hd hM hβ0 hgt)

/-- Two-sided increment bounds on `phiM d M β y - phiM d M β x` for any `x, y : ℝ`. -/
theorem phiM_sub_bounds {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    (x y : ℝ) :
    gammaStar d M β y * (y - x) ≤ phiM d M β y - phiM d M β x ∧
      phiM d M β y - phiM d M β x ≤ gammaStar d M β x * (y - x) := by
  have hx_eq := phiM_eq_eval_gammaStar hd hM hβ0 x
  have hy_eq := phiM_eq_eval_gammaStar hd hM hβ0 y
  have hxy := phiM_le_of_mem_gammaInterval hd hM hβ0 x (gammaStar_mem_gammaInterval hd hM hβ0 y)
  have hyx := phiM_le_of_mem_gammaInterval hd hM hβ0 y (gammaStar_mem_gammaInterval hd hM hβ0 x)
  exact ⟨by linarith, by linarith⟩

/-- Difference-quotient bounds on `(phiM d M β y - phiM d M β x) / (y - x)` for `x < y`. -/
theorem phiM_div_sub_bounds {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {x y : ℝ} (hxy : x < y) :
    gammaStar d M β y ≤ (phiM d M β y - phiM d M β x) / (y - x) ∧
      (phiM d M β y - phiM d M β x) / (y - x) ≤ gammaStar d M β x := by
  obtain ⟨h1, h2⟩ := phiM_sub_bounds hd hM hβ0 x y
  have hpos : 0 < y - x := sub_pos.mpr hxy
  exact ⟨(le_div_iff₀ hpos).mpr h1, (div_le_iff₀ hpos).mpr h2⟩

/-- `gammaStar d M β` is antitone on `ℝ`. -/
theorem antitone_gammaStar {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    Antitone (gammaStar d M β) := by
  intro x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · obtain ⟨h1, h2⟩ := phiM_div_sub_bounds hd hM hβ0 hlt
    exact h1.trans h2

/-- `phiM d M β` is strictly increasing on `ℝ`. -/
theorem strictMono_phiM {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    StrictMono (phiM d M β) := by
  intro x y hxy
  obtain ⟨h1, _⟩ := phiM_sub_bounds hd hM hβ0 x y
  have hmem := gammaStar_mem_gammaInterval hd hM hβ0 y
  rw [gammaInterval_def] at hmem
  have hg_pos : 0 < gammaStar d M β y := lt_of_lt_of_le (gMin_pos hd hβ0) hmem.1
  have hprod : 0 < gammaStar d M β y * (y - x) := mul_pos hg_pos (sub_pos.mpr hxy)
  linarith

/-- `x ↦ x + phiM d M β x` is strictly increasing on `ℝ`. -/
theorem strictMono_add_phiM {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    StrictMono (fun x ↦ x + phiM d M β x) :=
  fun _ _ hxy ↦ add_lt_add hxy (strictMono_phiM hd hM hβ0 hxy)

/-- `phiM d M β` is concave on `ℝ`. -/
theorem concaveOn_phiM {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    ConcaveOn ℝ Set.univ (phiM d M β) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let g := gammaStar d M β (a • x + b • y)
  have hg : g ∈ gammaInterval d β := gammaStar_mem_gammaInterval hd hM hβ0 _
  have heq := phiM_eq_eval_gammaStar hd hM hβ0 (a • x + b • y)
  have hx := phiM_le_of_mem_gammaInterval hd hM hβ0 x hg
  have hy := phiM_le_of_mem_gammaInterval hd hM hβ0 y hg
  have hlin : g * (a * x + b * y) + hFun M g =
      a * (g * x + hFun M g) + b * (g * y + hFun M g) := by
    linear_combination hFun M g * hab.symm
  dsimp only [g] at hx hy hlin
  simp only [smul_eq_mul] at heq hx hy hlin ⊢
  nlinarith

/-- `phiM d M β` is continuous on `ℝ`. -/
theorem continuous_phiM {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    Continuous (phiM d M β) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  obtain ⟨h1, h2⟩ := phiM_sub_bounds hd hM hβ0 x y
  have hgx := gammaStar_mem_gammaInterval hd hM hβ0 x
  have hgy := gammaStar_mem_gammaInterval hd hM hβ0 y
  rw [gammaInterval_def] at hgx hgy
  have hx1 := lt_of_le_of_lt hgx.2 (gMax_lt_one hd hβ0)
  have hx0 := lt_of_lt_of_le (gMin_pos hd hβ0) hgx.1
  have hy1 := lt_of_le_of_lt hgy.2 (gMax_lt_one hd hβ0)
  have hy0 := lt_of_lt_of_le (gMin_pos hd hβ0) hgy.1
  rcases le_total x y with hle | hle
  · have hnn : 0 ≤ y - x := sub_nonneg.mpr hle
    have habs_yx : |y - x| = y - x := abs_of_nonneg hnn
    have hnn_phi : 0 ≤ phiM d M β y - phiM d M β x := by nlinarith
    rw [abs_of_nonneg hnn_phi]
    nlinarith
  · have hnp : y - x ≤ 0 := sub_nonpos.mpr hle
    have habs_yx : |y - x| = x - y := by rw [abs_of_nonpos hnp]; ring
    have hnp_phi : phiM d M β y - phiM d M β x ≤ 0 := by nlinarith
    rw [abs_of_nonpos hnp_phi]
    nlinarith

end EnvelopeAndGammaStar

/-! ### Recursive system equivalence and unique optimal grid `optGridStd` -/

section SystemEquivalence

/-- Recursive system trajectory `u_0 = 0, u_1 = u₁, u_{m+1} = u₁ + φ_M(u_m)` (`m ≥ 1`). -/
noncomputable def sysSeq (d M : ℕ) (β u₁ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => u₁
  | m + 2 => u₁ + phiM d M β (sysSeq d M β u₁ (m + 1))

@[simp, grind =]
theorem sysSeq_zero (d M : ℕ) (β u₁ : ℝ) : sysSeq d M β u₁ 0 = 0 := by rfl

@[simp, grind =]
theorem sysSeq_one (d M : ℕ) (β u₁ : ℝ) : sysSeq d M β u₁ 1 = u₁ := by rfl

@[simp, grind =]
theorem sysSeq_add_two (d M : ℕ) (β u₁ : ℝ) (m : ℕ) :
    sysSeq d M β u₁ (m + 2) = u₁ + phiM d M β (sysSeq d M β u₁ (m + 1)) := by rfl

/-- Recurrence `sysSeq d M β u₁ (m + 1) = u₁ + phiM d M β (sysSeq d M β u₁ m)` for `1 ≤ m`. -/
theorem sysSeq_succ_of_one_le (d M : ℕ) (β u₁ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    sysSeq d M β u₁ (m + 1) = u₁ + phiM d M β (sysSeq d M β u₁ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [sysSeq_add_two]

/-- `u₁ ↦ sysSeq d M β u₁ m` is strictly increasing on `ℝ` for every `1 ≤ m`. -/
theorem strictMono_sysSeq {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {m : ℕ} (hm : 1 ≤ m) :
    StrictMono (fun u₁ ↦ sysSeq d M β u₁ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => intro a b hab; simpa using hab
  | succ k ih =>
    intro a b hab
    dsimp only
    rw [sysSeq_add_two, sysSeq_add_two]
    exact add_lt_add hab (strictMono_phiM hd hM hβ0 (ih (by omega) hab))

/-- Any vector satisfying the nonlinear system coincides with `sysSeq d M β (u ⟨0, _⟩)` on
`{0, ..., M}` and satisfies `sysSeq d M β (u ⟨0, _⟩) M = 1`. -/
theorem uExt_eq_sysSeq_of_system {d M : ℕ} (hM : 2 ≤ M) {β : ℝ}
    {u : EuclideanSpace ℝ (Fin (M - 1))}
    (hsys : ∀ m : ℕ, 2 ≤ m → m ≤ M →
      uExt M u m = u ⟨0, by omega⟩ + phiM d M β (uExt M u (m - 1))) :
    (∀ m : ℕ, m ≤ M → uExt M u m = sysSeq d M β (u ⟨0, by omega⟩) m) ∧
      sysSeq d M β (u ⟨0, by omega⟩) M = 1 := by
  have hall : ∀ m : ℕ, m ≤ M → uExt M u m = sysSeq d M β (u ⟨0, by omega⟩) m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rcases eq_or_ne m 0 with rfl | hm0
      · simpa using uExt_one hM u
      · rw [hsys (m + 1) (by omega) hm, Nat.add_sub_cancel, ih (by omega),
          sysSeq_succ_of_one_le _ _ _ _ (by omega)]
  exact ⟨hall, by rw [← hall M le_rfl, uExt_M (by omega)]⟩

/-- At most one vector in `EuclideanSpace ℝ (Fin (M - 1))` satisfies the nonlinear system. -/
theorem eq_of_system {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {u v : EuclideanSpace ℝ (Fin (M - 1))}
    (hu : ∀ m : ℕ, 2 ≤ m → m ≤ M →
      uExt M u m = u ⟨0, by omega⟩ + phiM d M β (uExt M u (m - 1)))
    (hv : ∀ m : ℕ, 2 ≤ m → m ≤ M →
      uExt M v m = v ⟨0, by omega⟩ + phiM d M β (uExt M v (m - 1))) :
    u = v := by
  obtain ⟨hu_seq, hu_M⟩ := uExt_eq_sysSeq_of_system hM hu
  obtain ⟨hv_seq, hv_M⟩ := uExt_eq_sysSeq_of_system hM hv
  have hu1 : u ⟨0, by omega⟩ = v ⟨0, by omega⟩ :=
    (strictMono_sysSeq hd (by omega : 1 ≤ M) hβ0 (by omega : 1 ≤ M)).injective
      (hu_M.trans hv_M.symm)
  ext k
  rw [← uExt_succ u k, ← uExt_succ v k, hu_seq (k.val + 1) (by omega),
    hv_seq (k.val + 1) (by omega), hu1]

/-- Every minimizer `u ∈ uGrid M` of `psiStd d M β` satisfies `psiStd d M β u = u ⟨0, _⟩` and
solves the nonlinear system `u_m = u_1 + φ_M(u_{m-1})` (`2 ≤ m ≤ M`). -/
theorem system_of_isMinOn_psiStd {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (hmin : IsMinOn (psiStd d M β) (uGrid M) u) :
    psiStd d M β u = u ⟨0, by omega⟩ ∧
      u ⟨0, by omega⟩ = optExpStd d M β ∧
      ∀ m : ℕ, 2 ≤ m → m ≤ M →
        uExt M u m = u ⟨0, by omega⟩ + phiM d M β (uExt M u (m - 1)) := by
  have hM1 : 1 ≤ M := by omega
  have hK_ne := nonempty_marginKnowledgeSet d β
  have hK_comp := isCompact_marginKnowledgeSet d β
  have hK_nontriv : ∃ α₁ ∈ marginKnowledgeSet d β, ∃ α₂ ∈ marginKnowledgeSet d β, α₁ ≠ α₂ :=
    ⟨0, by simp [marginKnowledgeSet_def], ⊤, by simp [marginKnowledgeSet_def], by simp⟩
  have hmin_obj : IsMinOn (psiObj d M β (marginKnowledgeSet d β)) (uGrid M) u := by
    rwa [show psiObj d M β (marginKnowledgeSet d β) = psiStd d M β from
      (funext (psiStd_def d M β)).symm]
  have hopt := psiObj_eq_optExp_of_isMinOn hd hM1 hβ0 hK_ne hK_comp Subset.rfl hu hmin_obj
  obtain ⟨α, _, _, hα_le, hα_top, hα_act⟩ := exists_active_margin_seq_of_isMinOn
    hd hM hβ0 hK_nontriv hK_comp Subset.rfl hu hmin_obj
  have h0_top : α ⟨0, hM1⟩ = ⊤ := hα_top (by simp [marginKnowledgeSet_def])
  have hu1_opt : u ⟨0, by omega⟩ = optExpStd d M β := by
    have hact0 := (hα_act ⟨0, hM1⟩).2
    rw [h0_top, etaBranch_zero_top hM1 β u, oracleExponent_top, EReal.coe_zero, sub_zero,
      uExt_one hM, ← optExpStd_def] at hact0
    exact EReal.coe_eq_coe_iff.mp hact0
  have hpsi_u1 : psiStd d M β u = u ⟨0, by omega⟩ := by
    rw [psiStd_def, hopt, ← optExpStd_def, hu1_opt]
  refine ⟨hpsi_u1, hu1_opt, fun m hm2 hmM ↦ ?_⟩
  let i : Fin M := ⟨m - 1, by omega⟩
  have hi_val : i.val = m - 1 := rfl
  have hi1 : 1 ≤ i.val := by omega
  have hαi_le : α i ≤ ENNReal.ofReal ((d : ℝ) / β) := hα_le i hi1
  have hαi_ne : α i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hαi_le
  have hgi_mem : batchGamma d β (α i) ∈ gammaInterval d β :=
    batchGamma_mem_gammaInterval hd hβ0 hαi_le
  have hact_i := (hα_act i).2
  rw [etaBranch_of_ne_top _ _ hαi_ne, oracleExponent_def,
    ite_eq_right_iff.mpr fun h ↦ (hαi_ne h).elim, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
    etaBranchOfGamma_def, ← optExpStd_def, ← hu1_opt] at hact_i
  have hm_succ : i.val + 1 = m := by omega
  rw [hm_succ, hi_val] at hact_i
  have hphi_le : phiM d M β (uExt M u (m - 1)) ≤ uExt M u m - u ⟨0, by omega⟩ := by
    calc phiM d M β (uExt M u (m - 1))
        ≤ batchGamma d β (α i) * uExt M u (m - 1) + hFun M (batchGamma d β (α i)) :=
          phiM_le_of_mem_gammaInterval hd hM1 hβ0 _ hgi_mem
      _ = uExt M u m - u ⟨0, by omega⟩ := by linarith
  have hphi_ge : uExt M u m - u ⟨0, by omega⟩ ≤ phiM d M β (uExt M u (m - 1)) := by
    rw [phiM_def]
    refine le_csInf ⟨_, _, hgi_mem, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    let αg := alphaOfGamma d β g
    have hαg_le := alphaOfGamma_le hd hβ0 hg
    have hαg_ne : αg ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hαg_le
    have hαg_K : αg ∈ marginKnowledgeSet d β := by
      rw [marginKnowledgeSet_def]; exact Or.inl ⟨zero_le, hαg_le⟩
    have hp_mem : (i, αg) ∈ paramSet M hM1 (marginKnowledgeSet d β) := by
      rw [paramSet_def]; exact Or.inl ⟨Set.mem_univ _, hαg_K, hαg_ne⟩
    have hsup := psiObj_eq_supEnvelope hd hM1 hβ0 hK_ne hK_comp Subset.rfl u
    have hle_sup := Optimization.le_supEnvelope (paramSet_isCompact hM1 hβ0 hK_comp Subset.rfl)
      (continuousOn_branchPayoff hd hM1 hβ0 Subset.rfl u) hp_mem
    rw [← hsup, ← psiStd_def, hpsi_u1, branchPayoff_def, etaBranch_of_ne_top _ _ hαg_ne,
      EReal.toReal_coe, oracleExponent_def, ite_eq_right_iff.mpr fun h ↦ (hαg_ne h).elim,
      etaBranchOfGamma_def, hm_succ, hi_val] at hle_sup
    dsimp [αg] at hle_sup
    rw [batchGamma_alphaOfGamma hd hβ0 hg] at hle_sup
    linarith
  linarith

/-- Unique optimal exponent grid `u⋆ ∈ uGridInterior M` minimizing `psiStd d M β` on `uGrid M`. -/
noncomputable def optGridStd (d M : ℕ) (β : ℝ) : EuclideanSpace ℝ (Fin (M - 1)) :=
  @dite _ (∃ u ∈ uGrid M, IsMinOn (psiStd d M β) (uGrid M) u)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional formula for `optGridStd`. -/
theorem optGridStd_def (d M : ℕ) (β : ℝ) :
    optGridStd d M β =
      @dite _ (∃ u ∈ uGrid M, IsMinOn (psiStd d M β) (uGrid M) u)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

private lemma exists_isMinOn_psiStd {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    ∃ u ∈ uGrid M, IsMinOn (psiStd d M β) (uGrid M) u := by
  obtain ⟨u, hu, hmin, _⟩ := exists_isMinOn_psiObj hd hM hβ0 (nonempty_marginKnowledgeSet d β)
    (isCompact_marginKnowledgeSet d β) Subset.rfl
  refine ⟨u, hu, ?_⟩
  rwa [show psiStd d M β = psiObj d M β (marginKnowledgeSet d β) from funext (psiStd_def d M β)]

/-- `optGridStd d M β` belongs to `uGrid M`. -/
theorem optGridStd_mem_uGrid {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    optGridStd d M β ∈ uGrid M := by
  have hex := exists_isMinOn_psiStd hd hM hβ0
  rw [optGridStd_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).1

/-- `optGridStd d M β` minimizes `psiStd d M β` on `uGrid M`. -/
theorem isMinOn_optGridStd {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    IsMinOn (psiStd d M β) (uGrid M) (optGridStd d M β) := by
  have hex := exists_isMinOn_psiStd hd hM hβ0
  rw [optGridStd_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).2

/-- `optGridStd d M β` lies strictly inside `uGridInterior M` (`2 ≤ M`). -/
theorem optGridStd_mem_uGridInterior {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    optGridStd d M β ∈ uGridInterior M := by
  have hM1 : 1 ≤ M := by omega
  have hK_nontriv : ∃ α₁ ∈ marginKnowledgeSet d β, ∃ α₂ ∈ marginKnowledgeSet d β, α₁ ≠ α₂ :=
    ⟨0, by simp [marginKnowledgeSet_def], ⊤, by simp [marginKnowledgeSet_def], by simp⟩
  have hmin : IsMinOn (psiObj d M β (marginKnowledgeSet d β)) (uGrid M) (optGridStd d M β) := by
    rw [show psiObj d M β (marginKnowledgeSet d β) = psiStd d M β from
      (funext (psiStd_def d M β)).symm]
    exact isMinOn_optGridStd hd hM1 hβ0
  exact (isMinOn_psiObj_mem_uGridInterior hd hM hβ0 hK_nontriv (isCompact_marginKnowledgeSet d β)
    Subset.rfl (optGridStd_mem_uGrid hd hM1 hβ0) hmin).1

/-- `psiStd d M β (optGridStd d M β) = optExpStd d M β`. -/
@[simp]
theorem psiStd_optGridStd {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    psiStd d M β (optGridStd d M β) = optExpStd d M β := by
  have hM1 : 1 ≤ M := by omega
  obtain ⟨h1, h2, _⟩ := system_of_isMinOn_psiStd hd hM hβ0
    (optGridStd_mem_uGrid hd hM1 hβ0) (isMinOn_optGridStd hd hM1 hβ0)
  exact h1.trans h2

/-- First coordinate `u_1^\star = optExpStd d M β`. -/
theorem optGridStd_first_eq_optExpStd {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    optGridStd d M β ⟨0, by omega⟩ = optExpStd d M β :=
  (system_of_isMinOn_psiStd hd hM hβ0 (optGridStd_mem_uGrid hd (by omega : 1 ≤ M) hβ0)
    (isMinOn_optGridStd hd (by omega : 1 ≤ M) hβ0)).2.1

/-- Extended first coordinate `uExt M (optGridStd d M β) 1 = optExpStd d M β`. -/
theorem uExt_optGridStd_one {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    uExt M (optGridStd d M β) 1 = optExpStd d M β := by
  rw [uExt_one hM, optGridStd_first_eq_optExpStd hd hM hβ0]

/-- `optGridStd d M β` satisfies the nonlinear system `u_m = ψ_M^\star + φ_M(u_{m-1})`
for `2 ≤ m ≤ M`. -/
theorem uExt_optGridStd_eq_add_phiM {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {m : ℕ} (hm2 : 2 ≤ m) (hmM : m ≤ M) :
    uExt M (optGridStd d M β) m =
      optExpStd d M β + phiM d M β (uExt M (optGridStd d M β) (m - 1)) := by
  have hM1 : 1 ≤ M := by omega
  obtain ⟨_, hu1, hsys⟩ := system_of_isMinOn_psiStd hd hM hβ0
    (optGridStd_mem_uGrid hd hM1 hβ0) (isMinOn_optGridStd hd hM1 hβ0)
  rw [hsys m hm2 hmM, hu1]

/-- `uExt M (optGridStd d M β) m = sysSeq d M β (optExpStd d M β) m` for all `m ≤ M`, and
`sysSeq d M β (optExpStd d M β) M = 1`. -/
theorem uExt_optGridStd_eq_sysSeq {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    (∀ m : ℕ, m ≤ M → uExt M (optGridStd d M β) m = sysSeq d M β (optExpStd d M β) m) ∧
      sysSeq d M β (optExpStd d M β) M = 1 := by
  have hM1 : 1 ≤ M := by omega
  obtain ⟨_, hu1, hsys⟩ := system_of_isMinOn_psiStd hd hM hβ0
    (optGridStd_mem_uGrid hd hM1 hβ0) (isMinOn_optGridStd hd hM1 hβ0)
  have := uExt_eq_sysSeq_of_system hM hsys
  rwa [hu1] at this

/-- Exact nonlinear-system characterization of `optGridStd d M β`. -/
theorem eq_optGridStd_iff_system {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {u : EuclideanSpace ℝ (Fin (M - 1))} :
    u = optGridStd d M β ↔
      ∀ m : ℕ, 2 ≤ m → m ≤ M →
        uExt M u m = u ⟨0, by omega⟩ + phiM d M β (uExt M u (m - 1)) := by
  have hM1 : 1 ≤ M := by omega
  obtain ⟨_, _, hsys_opt⟩ := system_of_isMinOn_psiStd hd hM hβ0
    (optGridStd_mem_uGrid hd hM1 hβ0) (isMinOn_optGridStd hd hM1 hβ0)
  exact ⟨fun h ↦ h ▸ hsys_opt, fun hsys ↦ eq_of_system hd hM hβ0 hsys hsys_opt⟩

/-- Global and constrained uniqueness of `optGridStd`: `IsMinOn (psiStd d M β) (uGrid M) u` holds
if and only if `u = optGridStd d M β`. -/
theorem isMinOn_psiStd_iff_eq_optGridStd {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) {u : EuclideanSpace ℝ (Fin (M - 1))} :
    IsMinOn (psiStd d M β) (uGrid M) u ↔ u = optGridStd d M β := by
  have hM1 : 1 ≤ M := by omega
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ isMinOn_optGridStd hd hM1 hβ0⟩
  set u₀ := optGridStd d M β
  have hu₀_grid : u₀ ∈ uGrid M := optGridStd_mem_uGrid hd hM1 hβ0
  have hu₀_min : IsMinOn (psiStd d M β) (uGrid M) u₀ := isMinOn_optGridStd hd hM1 hβ0
  have hK_nontriv : ∃ α₁ ∈ marginKnowledgeSet d β, ∃ α₂ ∈ marginKnowledgeSet d β, α₁ ≠ α₂ :=
    ⟨0, by simp [marginKnowledgeSet_def], ⊤, by simp [marginKnowledgeSet_def], by simp⟩
  have hu₀_min_obj : IsMinOn (psiObj d M β (marginKnowledgeSet d β)) (uGrid M) u₀ := by
    rwa [show psiObj d M β (marginKnowledgeSet d β) = psiStd d M β from
      (funext (psiStd_def d M β)).symm]
  obtain ⟨hu₀_int, h0_sub⟩ := isMinOn_psiObj_mem_uGridInterior hd hM hβ0 hK_nontriv
    (isCompact_marginKnowledgeSet d β) Subset.rfl hu₀_grid hu₀_min_obj
  have hle_u : psiStd d M β u ≤ psiStd d M β u₀ := hmin hu₀_grid
  have hge_u : psiStd d M β u₀ ≤ psiStd d M β u := by
    rw [TauCeti.mem_subdifferential_coe_iff] at h0_sub
    have h := h0_sub u
    rw [innerₗ_apply_apply, inner_zero_right, add_zero, ← psiStd_def, ← psiStd_def] at h
    exact h
  have heq_val : psiStd d M β u = psiStd d M β u₀ := le_antisymm hle_u hge_u
  by_contra hne
  have hint : u₀ ∈ interior (uGrid M) := uGridInterior_subset_interior_uGrid hM hu₀_int
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨r, hr_pos, hball⟩ := hint
  have hnorm_pos : 0 < ‖u - u₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let t : ℝ := min (1 / 2) (r / (2 * ‖u - u₀‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr_pos (by positivity))
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let w := (1 - t) • u₀ + t • u
  have hw_mem : w ∈ uGrid M := by
    refine hball (Metric.mem_ball.mpr ?_)
    rw [dist_eq_norm, show w - u₀ = t • (u - u₀) by dsimp [w]; module, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have hle : t ≤ r / (2 * ‖u - u₀‖) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle hnorm_pos.le
    have hsimp : r / (2 * ‖u - u₀‖) * ‖u - u₀‖ = r / 2 := by
      field_simp [hnorm_pos.ne']
    linarith
  have hconv := convexOn_psiObj hd hM1 hβ0 (nonempty_marginKnowledgeSet d β)
    (isCompact_marginKnowledgeSet d β) Subset.rfl
  have hw_le : psiStd d M β w ≤ psiStd d M β u₀ := by
    have hc := hconv.2 (Set.mem_univ u₀) (Set.mem_univ u) (sub_nonneg.mpr ht_lt1.le)
      ht_pos.le (by ring)
    simp only [smul_eq_mul, ← psiStd_def] at hc
    change psiStd d M β w ≤ (1 - t) * psiStd d M β u₀ + t * psiStd d M β u at hc
    rw [heq_val] at hc
    have hlin : (1 - t) * psiStd d M β u₀ + t * psiStd d M β u₀ = psiStd d M β u₀ := by ring
    linarith
  have hw_min : IsMinOn (psiStd d M β) (uGrid M) w := fun y hy ↦ hw_le.trans (hu₀_min hy)
  obtain ⟨_, _, hsys_w⟩ := system_of_isMinOn_psiStd hd hM hβ0 hw_mem hw_min
  obtain ⟨_, _, hsys_u₀⟩ := system_of_isMinOn_psiStd hd hM hβ0 hu₀_grid hu₀_min
  have hw_eq : w = u₀ := eq_of_system hd hM hβ0 hsys_w hsys_u₀
  have hsub0 : t • (u - u₀) = 0 := by
    calc t • (u - u₀) = w - u₀ := by dsimp [w]; module
      _ = 0 := sub_eq_zero.mpr hw_eq
  rcases smul_eq_zero.mp hsub0 with ht0 | h0
  · exact ht_pos.ne' ht0
  · exact hne (sub_eq_zero.mp h0)

/-- Equivalence between the variational minimization problem and the nonlinear system of
equations. -/
theorem prop_equiv_variational {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    (∃! u, u ∈ uGrid M ∧ IsMinOn (psiStd d M β) (uGrid M) u) ∧
      optGridStd d M β ∈ uGridInterior M ∧
      (∃! u : EuclideanSpace ℝ (Fin (M - 1)),
        ∀ m : ℕ, 2 ≤ m → m ≤ M →
          uExt M u m = u ⟨0, by omega⟩ + phiM d M β (uExt M u (m - 1))) ∧
      (∀ u : EuclideanSpace ℝ (Fin (M - 1)),
        (∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) →
          (IsMinOn (psiStd d M β) (uGrid M) u ↔
            ∀ m : ℕ, 2 ≤ m → m ≤ M →
              uExt M u m = u ⟨0, by omega⟩ + phiM d M β (uExt M u (m - 1)))) := by
  have hM1 : 1 ≤ M := by omega
  refine ⟨⟨optGridStd d M β,
    ⟨optGridStd_mem_uGrid hd hM1 hβ0, isMinOn_optGridStd hd hM1 hβ0⟩,
    fun u ⟨_, hmin⟩ ↦ (isMinOn_psiStd_iff_eq_optGridStd hd hM hβ0).mp hmin⟩,
    optGridStd_mem_uGridInterior hd hM hβ0,
    ⟨optGridStd d M β, (eq_optGridStd_iff_system hd hM hβ0).mp rfl,
      fun u hsys ↦ (eq_optGridStd_iff_system hd hM hβ0).mpr hsys⟩,
    fun u _ ↦ (isMinOn_psiStd_iff_eq_optGridStd hd hM hβ0).trans
      (eq_optGridStd_iff_system hd hM hβ0)⟩

/-- Optimal batch-rate exponent sequence `γ_{i+1} = γ*(u_i^\star)` (`i : Fin M`). -/
noncomputable def optGammaSeq (d M : ℕ) (β : ℝ) (i : Fin M) : ℝ :=
  gammaStar d M β (uExt M (optGridStd d M β) i.val)

/-- Definitional formula for `optGammaSeq`. -/
theorem optGammaSeq_def (d M : ℕ) (β : ℝ) (i : Fin M) :
    optGammaSeq d M β i = gammaStar d M β (uExt M (optGridStd d M β) i.val) := by rfl

/-- Every `optGammaSeq d M β i` lies in `gammaInterval d β`. -/
theorem optGammaSeq_mem_gammaInterval {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    (i : Fin M) :
    optGammaSeq d M β i ∈ gammaInterval d β :=
  gammaStar_mem_gammaInterval hd hM hβ0 _

/-- `optGammaSeq d M β` is antitone on `Fin M`. -/
theorem antitone_optGammaSeq {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    Antitone (optGammaSeq d M β) := by
  intro i j hij
  rw [optGammaSeq_def, optGammaSeq_def]
  have hu_step := (mem_uGrid_iff_uExt_le hM).mp (optGridStd_mem_uGrid hd hM hβ0)
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ M →
      uExt M (optGridStd d M β) a ≤ uExt M (optGridStd d M β) b := by
    intro a b hab hbM
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction c with
    | zero => simp
    | succ c ih => exact (ih (by omega) (by omega)).trans (hu_step ⟨a + c, by omega⟩)
  exact antitone_gammaStar hd hM hβ0 (hmono i.val j.val hij (by omega))

/-- Explicit affine recurrence `u_{i+1}^\star = ψ_M^\star + γ_{i+1} u_i^\star + h_M(γ_{i+1})`
for `1 ≤ i.val`. -/
theorem uExt_optGridStd_succ_eq_eval_optGammaSeq {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) {i : Fin M} (hi : 1 ≤ i.val) :
    uExt M (optGridStd d M β) (i.val + 1) =
      optExpStd d M β + optGammaSeq d M β i * uExt M (optGridStd d M β) i.val +
        hFun M (optGammaSeq d M β i) := by
  have hM1 : 1 ≤ M := by omega
  rw [uExt_optGridStd_eq_add_phiM hd hM hβ0 (by omega) (by omega), Nat.add_sub_cancel,
    phiM_eq_eval_gammaStar hd hM1 hβ0, ← optGammaSeq_def]
  ring

/-- Canonical active margin sequence `α_1 = ⊤`, `α_{i+1} = alphaOfGamma d β γ_{i+1}` (`1 ≤ i.val`)
associated with `optGridStd d M β`. -/
noncomputable def optAlphaSeq (d M : ℕ) (β : ℝ) (i : Fin M) : ℝ≥0∞ :=
  if i.val = 0 then ⊤ else alphaOfGamma d β (optGammaSeq d M β i)

/-- Definitional formula for `optAlphaSeq`. -/
theorem optAlphaSeq_def (d M : ℕ) (β : ℝ) (i : Fin M) :
    optAlphaSeq d M β i =
      if i.val = 0 then ⊤ else alphaOfGamma d β (optGammaSeq d M β i) := by rfl

@[simp]
theorem optAlphaSeq_zero {d M : ℕ} (hM : 1 ≤ M) (β : ℝ) :
    optAlphaSeq d M β ⟨0, hM⟩ = ⊤ := by simp [optAlphaSeq_def]

theorem optAlphaSeq_of_one_le {d M : ℕ} (β : ℝ) {i : Fin M} (hi : 1 ≤ i.val) :
    optAlphaSeq d M β i = alphaOfGamma d β (optGammaSeq d M β i) := by
  rw [optAlphaSeq_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- `optAlphaSeq` is bounded by `d / β` for `1 ≤ i.val`, belongs to `marginKnowledgeSet d β`,
inverts `batchGamma`, is antitone on `Fin M`, and attains `optExpStd` on every branch. -/
theorem optAlphaSeq_properties {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    (∀ i : Fin M, optAlphaSeq d M β i ∈ marginKnowledgeSet d β) ∧
      Antitone (optAlphaSeq d M β) ∧
      (∀ i : Fin M, 1 ≤ i.val →
        optAlphaSeq d M β i ≤ ENNReal.ofReal ((d : ℝ) / β) ∧
          batchGamma d β (optAlphaSeq d M β i) = optGammaSeq d M β i) ∧
      (∀ i : Fin M,
        etaBranch d M β i (optGridStd d M β) (optAlphaSeq d M β i) -
          (oracleExponent d M β (optAlphaSeq d M β i) : EReal) =
            (optExpStd d M β : EReal)) := by
  have hM1 : 1 ≤ M := by omega
  have hfin : ∀ i : Fin M, 1 ≤ i.val →
      optAlphaSeq d M β i ≤ ENNReal.ofReal ((d : ℝ) / β) ∧
        batchGamma d β (optAlphaSeq d M β i) = optGammaSeq d M β i := fun i hi ↦ by
    rw [optAlphaSeq_of_one_le β hi]
    have hg := optGammaSeq_mem_gammaInterval hd hM1 hβ0 i
    exact ⟨alphaOfGamma_le hd hβ0 hg, batchGamma_alphaOfGamma hd hβ0 hg⟩
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, hfin, fun i ↦ ?_⟩
  · by_cases hi0 : i.val = 0
    · simp [optAlphaSeq_def, hi0, marginKnowledgeSet_def]
    · rw [marginKnowledgeSet_def]
      exact Or.inl ⟨zero_le, (hfin i (by omega)).1⟩
  · by_cases hi0 : i.val = 0
    · simp [optAlphaSeq_def, hi0]
    · have hi1 : 1 ≤ i.val := by omega
      have hj1 : 1 ≤ j.val := by omega
      rw [optAlphaSeq_of_one_le β hi1, optAlphaSeq_of_one_le β hj1, alphaOfGamma_def,
        alphaOfGamma_def]
      refine ENNReal.ofReal_le_ofReal ?_
      have hg_le := antitone_optGammaSeq hd hM1 hβ0 hij
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      have hmul : (2 * β + d) * optGammaSeq d M β j ≤ (2 * β + d) * optGammaSeq d M β i :=
        mul_le_mul_of_nonneg_left hg_le (by positivity)
      have hdiv := div_le_div_of_nonneg_right hmul hβ0.le
      linarith
  · by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hM1⟩ := Fin.ext hi0
      rw [hi_eq, optAlphaSeq_zero, etaBranch_zero_top hM1 β _, oracleExponent_top,
        EReal.coe_zero, sub_zero, uExt_optGridStd_one hd hM hβ0]
    · have hi1 : 1 ≤ i.val := by omega
      obtain ⟨hle, hbg⟩ := hfin i hi1
      have hne : optAlphaSeq d M β i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
      rw [etaBranch_of_ne_top _ _ hne, oracleExponent_def,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim, ← EReal.coe_sub]
      refine EReal.coe_eq_coe_iff.mpr ?_
      rw [etaBranchOfGamma_def, hbg, uExt_optGridStd_succ_eq_eval_optGammaSeq hd hM hβ0 hi1]
      ring

end SystemEquivalence

/-! ### Quantitative bounds on `optExpStd` and consecutive grid-gap ratios -/

section QuantitativeBounds

/-- Inverse-power geometric sum `S_n(a) = ∑_{k=0}^{n-1} a^{-k}`. -/
noncomputable def invGeomSum (n : ℕ) (a : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, a ^ (-(k : ℤ))

/-- Definitional formula for `invGeomSum`. -/
theorem invGeomSum_def (n : ℕ) (a : ℝ) :
    invGeomSum n a = ∑ k ∈ Finset.range n, a ^ (-(k : ℤ)) := by rfl

@[simp, grind =]
theorem invGeomSum_zero (a : ℝ) : invGeomSum 0 a = 0 := by simp [invGeomSum_def]

theorem invGeomSum_succ (n : ℕ) (a : ℝ) :
    invGeomSum (n + 1) a = invGeomSum n a + a ^ (-(n : ℤ)) := by
  rw [invGeomSum_def, invGeomSum_def, Finset.sum_range_succ]

/-- `invGeomSum n a` is nonnegative when `0 ≤ a`. -/
theorem invGeomSum_nonneg (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ invGeomSum n a := by
  rw [invGeomSum_def]
  exact Finset.sum_nonneg fun k _ ↦ zpow_nonneg ha _

/-- Exact algebraic relation `a^n * S_n(a) = a * geomPoly n a` for `a ≠ 0` and all `n : ℕ`. -/
theorem zpow_mul_invGeomSum_eq_mul_geomPoly (n : ℕ) {a : ℝ} (ha : a ≠ 0) :
    a ^ (n : ℤ) * invGeomSum n a = a * geomPoly n a := by
  induction n with
  | zero => simp [geomPoly_def]
  | succ n ih =>
    have hz1 : a ^ (n : ℤ) * a ^ (-(n : ℤ)) = 1 := by
      rw [← zpow_add₀ ha, add_neg_cancel, zpow_zero]
    rw [invGeomSum_succ, mul_add,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, zpow_add₀ ha, zpow_one,
      show a ^ (n : ℤ) * a * invGeomSum n a = a * (a ^ (n : ℤ) * invGeomSum n a) by ring,
      ih, show a ^ (n : ℤ) * a * a ^ (-(n : ℤ)) = a * (a ^ (n : ℤ) * a ^ (-(n : ℤ))) by ring,
      hz1, mul_one, geomPoly_def (n + 1), Finset.sum_range_succ', pow_zero]
    rw [geomPoly_def n, Finset.mul_sum]
    have hsum : ∑ i ∈ Finset.range n, a * a ^ i = ∑ k ∈ Finset.range n, a ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ (pow_succ' a k).symm
    rw [hsum]
    ring

/-- Parameterized lower bound on `u_1^\star = optExpStd d M β` for any `c ∈ gammaInterval d β`. -/
theorem lemma_u1_lb_strengthen {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {c : ℝ} (hc : c ∈ gammaInterval d β) :
    (c⁻¹ * (gMax d β) ^ (-((M : ℤ) - 3)) * (1 - hFun M c) -
        hFun M (gMax d β) * invGeomSum (M - 2) (gMax d β)) /
      (invGeomSum (M - 2) (gMax d β) + gMax d β + c⁻¹ * (gMax d β) ^ (-((M : ℤ) - 3))) ≤
      optExpStd d M β := by
  have hM1 : 1 ≤ M := by omega
  set u := optGridStd d M β
  set u₁ := optExpStd d M β
  set g := gMax d β
  have hg_mem : g ∈ gammaInterval d β := by
    rw [gammaInterval_def]; exact ⟨(gMin_lt_gMax_of_pos hd hβ0).le, le_rfl⟩
  have hg_Ioo := gammaInterval_subset_Ioo hd hβ0 hg_mem
  have hc_Ioo := gammaInterval_subset_Ioo hd hβ0 hc
  have hg_pos : 0 < g := hg_Ioo.1
  have hc_pos : 0 < c := hc_Ioo.1
  have hstep_ineq : ∀ m : ℕ, 2 ≤ m → m ≤ M → ∀ γ ∈ gammaInterval d β,
      uExt M u m - γ * uExt M u (m - 1) - hFun M γ ≤ u₁ := by
    intro m hm2 hmM γ hγ
    have hsys := uExt_optGridStd_eq_add_phiM hd hM hβ0 hm2 hmM
    have hphi := phiM_le_of_mem_gammaInterval hd hM1 hβ0 (uExt M u (m - 1)) hγ
    linarith
  have hsum_ineq : (g ^ (-((M : ℤ) - 3)) * uExt M u (M - 1) - g * u₁) -
      hFun M g * invGeomSum (M - 2) g ≤ u₁ * invGeomSum (M - 2) g := by
    let f : ℕ → ℝ := fun k ↦ g ^ (-((k : ℤ) - 1)) * uExt M u (k + 1)
    have hterm : ∀ k ∈ Finset.range (M - 2),
        (f (k + 1) - f k) - hFun M g * g ^ (-(k : ℤ)) ≤ u₁ * g ^ (-(k : ℤ)) := by
      intro k hk
      have hkM : k < M - 2 := Finset.mem_range.mp hk
      have hs := hstep_ineq (k + 2) (by omega) (by omega) g hg_mem
      have hmul := mul_le_mul_of_nonneg_right hs (zpow_nonneg hg_pos.le (-(k : ℤ)))
      have hf1 : f (k + 1) = uExt M u (k + 2) * g ^ (-(k : ℤ)) := by
        change g ^ (-(((k + 1 : ℕ) : ℤ) - 1)) * uExt M u (k + 1 + 1) =
          uExt M u (k + 2) * g ^ (-(k : ℤ))
        have hexp : -(((k + 1 : ℕ) : ℤ) - 1) = -(k : ℤ) := by push_cast; ring
        rw [hexp, show k + 1 + 1 = k + 2 from rfl, mul_comm]
      have hf0 : f k = (g * uExt M u (k + 1)) * g ^ (-(k : ℤ)) := by
        dsimp [f]
        have hz : g ^ (-((k : ℤ) - 1)) = g ^ (-(k : ℤ)) * g := by
          rw [show -((k : ℤ) - 1) = -(k : ℤ) + 1 by ring, zpow_add₀ hg_pos.ne', zpow_one]
        rw [hz]; ring
      rw [show k + 2 - 1 = k + 1 by omega] at hmul
      linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub f (M - 2), ← Finset.mul_sum,
      ← Finset.mul_sum, ← invGeomSum_def] at hsum
    have hf_top : f (M - 2) = g ^ (-((M : ℤ) - 3)) * uExt M u (M - 1) := by
      change g ^ (-(((M - 2 : ℕ) : ℤ) - 1)) * uExt M u (M - 2 + 1) = _
      rw [show ((M - 2 : ℕ) : ℤ) - 1 = (M : ℤ) - 3 by omega,
        show M - 2 + 1 = M - 1 by omega]
    have hf_bot : f 0 = g * u₁ := by
      change g ^ (-(((0 : ℕ) : ℤ) - 1)) * uExt M u (0 + 1) = g * u₁
      rw [show -(((0 : ℕ) : ℤ) - 1) = (1 : ℤ) by norm_num, zpow_one,
        show 0 + 1 = 1 from rfl, uExt_optGridStd_one hd hM hβ0]
    linarith
  have hlast := hstep_ineq M hM le_rfl c hc
  rw [uExt_M hM1] at hlast
  have huM1 : 1 - u₁ - hFun M c ≤ c * uExt M u (M - 1) := by linarith
  have hw_pos : 0 < c⁻¹ * g ^ (-((M : ℤ) - 3)) :=
    mul_pos (inv_pos.mpr hc_pos) (zpow_pos hg_pos _)
  have hmul_last := mul_le_mul_of_nonneg_left huM1 hw_pos.le
  have hsimp_rhs : (c⁻¹ * g ^ (-((M : ℤ) - 3))) * (c * uExt M u (M - 1)) =
      g ^ (-((M : ℤ) - 3)) * uExt M u (M - 1) := by
    calc (c⁻¹ * g ^ (-((M : ℤ) - 3))) * (c * uExt M u (M - 1))
        = (c⁻¹ * c) * g ^ (-((M : ℤ) - 3)) * uExt M u (M - 1) := by ring
      _ = g ^ (-((M : ℤ) - 3)) * uExt M u (M - 1) := by rw [inv_mul_cancel₀ hc_pos.ne', one_mul]
  rw [hsimp_rhs] at hmul_last
  have hden_pos : 0 < invGeomSum (M - 2) g + g + c⁻¹ * g ^ (-((M : ℤ) - 3)) :=
    add_pos (add_pos_of_nonneg_of_pos (invGeomSum_nonneg _ hg_pos.le) hg_pos) hw_pos
  rw [div_le_iff₀ hden_pos]
  linarith

/-- Specialization of `lemma_u1_lb_strengthen` at `c = gMax d β`:
`(gMax d β) ^ (M - 1) / (geomPoly M (gMax d β)) ^ 2 ≤ optExpStd d M β`. -/
theorem optExpStd_ge_div_geomPoly_sq {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    (gMax d β) ^ (M - 1) / (geomPoly M (gMax d β)) ^ 2 ≤ optExpStd d M β := by
  set g := gMax d β
  have hg_mem : g ∈ gammaInterval d β := by
    rw [gammaInterval_def]; exact ⟨(gMin_lt_gMax_of_pos hd hβ0).le, le_rfl⟩
  have hg_Ioo := gammaInterval_subset_Ioo hd hβ0 hg_mem
  have hg_pos : 0 < g := hg_Ioo.1
  have hlb := lemma_u1_lb_strengthen hd hM hβ0 hg_mem
  refine le_trans ?_ hlb
  refine le_of_eq ?_
  have hz_term : g ^ (M - 2) * (g⁻¹ * g ^ (-((M : ℤ) - 3))) = 1 := by
    rw [← zpow_natCast g (M - 2), ← zpow_neg_one g, ← zpow_add₀ hg_pos.ne',
      ← zpow_add₀ hg_pos.ne',
      show ((M - 2 : ℕ) : ℤ) + (-1 + -((M : ℤ) - 3)) = 0 by omega, zpow_zero]
  have hz_sum : g ^ (M - 2) * invGeomSum (M - 2) g = g * geomPoly (M - 2) g := by
    rw [← zpow_natCast g (M - 2)]
    exact zpow_mul_invGeomSum_eq_mul_geomPoly (M - 2) hg_pos.ne'
  have hpoly_split : geomPoly M g = 1 + g * geomPoly (M - 2) g + g ^ (M - 1) := by
    have hm1 : geomPoly M g = geomPoly (M - 1) g + g ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega]
      rw [geomPoly_def, Finset.sum_range_succ, ← geomPoly_def]
    have hm2 : geomPoly (M - 1) g = 1 + g * geomPoly (M - 2) g := by
      conv_lhs => rw [show M - 1 = (M - 2) + 1 by omega]
      rw [geomPoly_def, Finset.sum_range_succ', pow_zero, geomPoly_def, Finset.mul_sum]
      simp_rw [← pow_succ']
      ring
    rw [hm1, hm2]
  have hp_pos : 0 < geomPoly M g := by linarith [geomPoly_pos (by omega : 1 ≤ M) hg_pos.le]
  have hden_eq : g ^ (M - 2) * (invGeomSum (M - 2) g + g + g⁻¹ * g ^ (-((M : ℤ) - 3))) =
      geomPoly M g := by
    have hpow : g ^ (M - 2) * g = g ^ (M - 1) := by
      rw [← pow_succ, show M - 2 + 1 = M - 1 by omega]
    calc g ^ (M - 2) * (invGeomSum (M - 2) g + g + g⁻¹ * g ^ (-((M : ℤ) - 3)))
        = g ^ (M - 2) * invGeomSum (M - 2) g + g ^ (M - 2) * g +
            g ^ (M - 2) * (g⁻¹ * g ^ (-((M : ℤ) - 3))) := by ring
      _ = g * geomPoly (M - 2) g + g ^ (M - 1) + 1 := by rw [hz_sum, hpow, hz_term]
      _ = geomPoly M g := by linarith [hpoly_split]
  have hnum_eq : g ^ (M - 2) * (g⁻¹ * g ^ (-((M : ℤ) - 3)) * (1 - hFun M g) -
        hFun M g * invGeomSum (M - 2) g) = g ^ (M - 1) / geomPoly M g := by
    have hh : hFun M g = (geomPoly M g)⁻¹ := hFun_eq_inv_geomPoly hg_Ioo.2.ne
    calc g ^ (M - 2) * (g⁻¹ * g ^ (-((M : ℤ) - 3)) * (1 - hFun M g) -
            hFun M g * invGeomSum (M - 2) g)
        = (g ^ (M - 2) * (g⁻¹ * g ^ (-((M : ℤ) - 3)))) * (1 - hFun M g) -
            hFun M g * (g ^ (M - 2) * invGeomSum (M - 2) g) := by ring
      _ = 1 * (1 - (geomPoly M g)⁻¹) - (geomPoly M g)⁻¹ * (g * geomPoly (M - 2) g) := by
          rw [hz_term, hz_sum, hh]
      _ = (geomPoly M g - (1 + g * geomPoly (M - 2) g)) / geomPoly M g := by
          field_simp [hp_pos.ne']; ring
      _ = g ^ (M - 1) / geomPoly M g := by rw [hpoly_split]; ring
  have hpow_ne : g ^ (M - 2) ≠ 0 := pow_ne_zero _ hg_pos.ne'
  have horig_den_ne : invGeomSum (M - 2) g + g + g⁻¹ * g ^ (-((M : ℤ) - 3)) ≠ 0 :=
    fun h0 ↦ hp_pos.ne' (by rw [← hden_eq, h0, mul_zero])
  rw [eq_div_iff horig_den_ne]
  apply mul_left_cancel₀ hpow_ne
  calc g ^ (M - 2) * (g ^ (M - 1) / (geomPoly M g) ^ 2 *
          (invGeomSum (M - 2) g + g + g⁻¹ * g ^ (-((M : ℤ) - 3))))
      = g ^ (M - 1) / (geomPoly M g) ^ 2 *
          (g ^ (M - 2) * (invGeomSum (M - 2) g + g + g⁻¹ * g ^ (-((M : ℤ) - 3)))) := by ring
    _ = g ^ (M - 1) / (geomPoly M g) ^ 2 * geomPoly M g := by rw [hden_eq]
    _ = g ^ (M - 1) / geomPoly M g := by field_simp [hp_pos.ne']
    _ = g ^ (M - 2) * (g⁻¹ * g ^ (-((M : ℤ) - 3)) * (1 - hFun M g) -
          hFun M g * invGeomSum (M - 2) g) := hnum_eq.symm

/-- `g ↦ g * hFunDeriv M g - hFun M g` is strictly increasing on `(0, 1)` (`2 ≤ M`). -/
theorem strictMonoOn_mul_hFunDeriv_sub_hFun {M : ℕ} (hM : 2 ≤ M) :
    StrictMonoOn (fun g ↦ g * hFunDeriv M g - hFun M g) (Set.Ioo (0 : ℝ) 1) := by
  have hM1 : 1 ≤ M := by omega
  have hderiv_at : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun g ↦ g * hFunDeriv M g - hFun M g)
        (x * ((2 * (geomPolyDeriv M x) ^ 2 - geomPoly M x * geomPolyDeriv2 M x) /
          (geomPoly M x) ^ 3)) x := by
    intro x hx
    have hp_ne : geomPoly M x ≠ 0 := by linarith [geomPoly_pos hM1 hx.1.le]
    have hd2 : HasDerivAt (hFunDeriv M)
        ((2 * (geomPolyDeriv M x) ^ 2 - geomPoly M x * geomPolyDeriv2 M x) /
          (geomPoly M x) ^ 3) x := by
      have hq : HasDerivAt (fun t ↦ (geomPoly M t) ^ 2)
          (2 * geomPoly M x * geomPolyDeriv M x) x := by
        simpa [mul_comm, mul_assoc] using (hasDerivAt_geomPoly M x).fun_pow 2
      have hnum : HasDerivAt (fun t ↦ -geomPolyDeriv M t) (-geomPolyDeriv2 M x) x :=
        (hasDerivAt_geomPolyDeriv M x).fun_neg
      have hdiv := hnum.fun_div hq (pow_ne_zero 2 hp_ne)
      rw [show hFunDeriv M = fun t ↦ -geomPolyDeriv M t / (geomPoly M t) ^ 2 from
        funext (hFunDeriv_def M)]
      convert hdiv using 1
      field_simp [hp_ne]
      ring
    have hmul : HasDerivAt (fun g ↦ g * hFunDeriv M g)
        (1 * hFunDeriv M x + x *
          ((2 * (geomPolyDeriv M x) ^ 2 - geomPoly M x * geomPolyDeriv2 M x) /
            (geomPoly M x) ^ 3)) x :=
      (hasDerivAt_id x).mul hd2
    convert hmul.sub (hasDerivAt_hFun hM1 hx.1.le hx.2) using 1
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro x hx
    exact (hderiv_at x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hderiv_at x hx).deriv]
    exact mul_pos hx.1 (div_pos (two_sq_geomPolyDeriv_sub_mul_pos hM hx.1)
      (pow_pos (by linarith [geomPoly_pos hM1 hx.1.le]) 3))

/-- Exact polynomial identity `(1 - g) * geomPolyDeriv M g = geomPoly M g - M * g ^ (M - 1)`
for `1 ≤ M`. -/
theorem one_sub_mul_geomPolyDeriv {M : ℕ} (hM : 1 ≤ M) (g : ℝ) :
    (1 - g) * geomPolyDeriv M g = geomPoly M g - (M : ℝ) * g ^ (M - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
  induction k with
  | zero => simp [geomPolyDeriv_def, geomPoly_def]
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    have ih' := ih hk1
    have hd_succ : geomPolyDeriv (k + 1 + 1) g =
        geomPolyDeriv (k + 1) g + ((k + 1 : ℕ) : ℝ) * g ^ k := by
      rw [geomPolyDeriv_def (k + 1 + 1), Finset.sum_range_succ, ← geomPolyDeriv_def (k + 1),
        Nat.add_sub_cancel]
    have hp_succ : geomPoly (k + 1 + 1) g = geomPoly (k + 1) g + g ^ (k + 1) := by
      rw [geomPoly_def (k + 1 + 1), Finset.sum_range_succ, ← geomPoly_def (k + 1)]
    rw [hd_succ, hp_succ, mul_add, ih']
    simp only [Nat.add_sub_cancel]
    have hpow : g * g ^ k = g ^ (k + 1) := by rw [pow_succ']
    push_cast
    linear_combination -(k + 1 : ℝ) * hpow

/-- Explicit rational formula for `1 + g * hFunDeriv M g - hFun M g`. -/
theorem one_add_mul_hFunDeriv_sub_hFun_eq {M : ℕ} (hM : 1 ≤ M) {g : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g < 1) :
    1 + g * hFunDeriv M g - hFun M g =
      g ^ M * ((M : ℝ) * (1 - g) - 1 + g ^ M) / (1 - g ^ M) ^ 2 := by
  have hp_pos : 0 < geomPoly M g := by linarith [geomPoly_pos hM hg0]
  have h1g_pos : 0 < 1 - g := sub_pos.mpr hg1
  have hprod : (1 - g) * geomPoly M g = 1 - g ^ M := by
    rw [geomPoly_def]; simpa [mul_comm] using geom_sum_mul_neg g M
  have h1gM_pos : 0 < 1 - g ^ M := by rw [← hprod]; exact mul_pos h1g_pos hp_pos
  have hd_id := one_sub_mul_geomPolyDeriv hM g
  have hpowM : g * g ^ (M - 1) = g ^ M := by
    rw [← pow_succ', show M - 1 + 1 = M by omega]
  rw [hFunDeriv_def, hFun_eq_inv_geomPoly hg1.ne]
  rw [eq_div_iff (pow_ne_zero 2 h1gM_pos.ne')]
  have hsq : (1 - g ^ M) ^ 2 = (1 - g) ^ 2 * (geomPoly M g) ^ 2 := by
    rw [← hprod]; ring
  rw [hsq]
  have lhs_eq : (1 + g * (-geomPolyDeriv M g / (geomPoly M g) ^ 2) - (geomPoly M g)⁻¹) *
        ((1 - g) ^ 2 * (geomPoly M g) ^ 2) =
      (1 - g) * ((1 - g) * geomPoly M g) * geomPoly M g -
        g * (1 - g) * ((1 - g) * geomPolyDeriv M g) -
        (1 - g) * ((1 - g) * geomPoly M g) := by
    field_simp [hp_pos.ne']
    ring
  rw [lhs_eq, hprod, hd_id]
  calc (1 - g) * (1 - g ^ M) * geomPoly M g -
          g * (1 - g) * (geomPoly M g - (M : ℝ) * g ^ (M - 1)) - (1 - g) * (1 - g ^ M)
      = ((1 - g ^ M) - g) * ((1 - g) * geomPoly M g) +
          (1 - g) * (M : ℝ) * (g * g ^ (M - 1)) - (1 - g) * (1 - g ^ M) := by ring
    _ = ((1 - g ^ M) - g) * (1 - g ^ M) +
          (1 - g) * (M : ℝ) * g ^ M - (1 - g) * (1 - g ^ M) := by rw [hprod, hpowM]
    _ = g ^ M * ((M : ℝ) * (1 - g) - 1 + g ^ M) := by ring

/-- Upper bound `optExpStd d M β ≤ ((M + 1) * gMax^{M-1}) / (1 - gMax)^2`. -/
theorem lem_u1_upper_bound {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    optExpStd d M β ≤ ((M : ℝ) + 1) * (gMax d β) ^ (M - 1) / (1 - gMax d β) ^ 2 := by
  have hM1 : 1 ≤ M := by omega
  set g := gMax d β
  have hg_mem : g ∈ gammaInterval d β := by
    rw [gammaInterval_def]; exact ⟨(gMin_lt_gMax_of_pos hd hβ0).le, le_rfl⟩
  have hg_Ioo := gammaInterval_subset_Ioo hd hβ0 hg_mem
  have hg_pos : 0 < g := hg_Ioo.1
  have hg_lt1 : g < 1 := hg_Ioo.2
  have h1g_pos : 0 < 1 - g := sub_pos.mpr hg_lt1
  let iM : Fin M := ⟨M - 1, by omega⟩
  set gM := optGammaSeq d M β iM
  have hgM_mem : gM ∈ gammaInterval d β := optGammaSeq_mem_gammaInterval hd hM1 hβ0 iM
  have hgM_Ioo := gammaInterval_subset_Ioo hd hβ0 hgM_mem
  rcases eq_or_lt_of_le (by rw [gammaInterval_def] at hgM_mem; exact hgM_mem.2 : gM ≤ g) with
    hgM_eq | hgM_lt
  · have hall_g : ∀ i : Fin M, optGammaSeq d M β i = g := fun i ↦ by
      have hle1 : gM ≤ optGammaSeq d M β i :=
        antitone_optGammaSeq hd hM1 hβ0 (Fin.le_def.mpr (by change i.val ≤ M - 1; omega))
      have hle2 : optGammaSeq d M β i ≤ g := by
        have hm := optGammaSeq_mem_gammaInterval hd hM1 hβ0 i
        rw [gammaInterval_def] at hm; exact hm.2
      linarith
    have hp_step : ∀ n : ℕ, 1 + g * geomPoly n g = geomPoly (n + 1) g := fun n ↦ by
      rw [geomPoly_def n, geomPoly_def (n + 1), Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      have hs : ∑ i ∈ Finset.range n, g * g ^ i = ∑ k ∈ Finset.range n, g ^ (k + 1) :=
        Finset.sum_congr rfl fun k _ ↦ (pow_succ' g k).symm
      rw [hs, add_comm]
    have hrec : ∀ k : ℕ, 1 ≤ k → k ≤ M →
        uExt M (optGridStd d M β) k =
          optExpStd d M β * geomPoly k g + hFun M g * geomPoly (k - 1) g := by
      intro k hk1
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      induction r with
      | zero =>
        intro _
        simp [geomPoly_def, uExt_optGridStd_one hd hM hβ0]
      | succ r ih =>
        intro hrM
        let idx : Fin M := ⟨r + 1, by omega⟩
        have hstep := uExt_optGridStd_succ_eq_eval_optGammaSeq hd hM hβ0
          (i := idx) (show 1 ≤ idx.val by dsimp [idx]; omega)
        dsimp [idx] at hstep
        rw [hstep, hall_g ⟨r + 1, by omega⟩, ih (by omega) (by omega)]
        simp only [Nat.add_sub_cancel]
        rw [← hp_step (r + 1), ← hp_step r]
        ring
    have hM_eq := hrec M hM1 le_rfl
    rw [uExt_M hM1, hFun_eq_inv_geomPoly hg_lt1.ne] at hM_eq
    have hp_pos : 0 < geomPoly M g := by linarith [geomPoly_pos hM1 hg_pos.le]
    have hp_split : geomPoly M g = geomPoly (M - 1) g + g ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega]
      rw [geomPoly_def, Finset.sum_range_succ, ← geomPoly_def]
    have hu1_exact : optExpStd d M β = g ^ (M - 1) / (geomPoly M g) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hp_pos.ne')]
      have hmul : geomPoly M g =
          optExpStd d M β * (geomPoly M g) ^ 2 + geomPoly (M - 1) g := by
        calc geomPoly M g = 1 * geomPoly M g := (one_mul _).symm
          _ = (optExpStd d M β * geomPoly M g + (geomPoly M g)⁻¹ * geomPoly (M - 1) g) *
                geomPoly M g := congrArg (· * geomPoly M g) hM_eq
          _ = optExpStd d M β * (geomPoly M g) ^ 2 +
                (geomPoly M g)⁻¹ * geomPoly (M - 1) g * geomPoly M g := by ring
          _ = optExpStd d M β * (geomPoly M g) ^ 2 + geomPoly (M - 1) g := by
                rw [mul_comm ((geomPoly M g)⁻¹ * _), ← mul_assoc,
                  mul_inv_cancel₀ hp_pos.ne', one_mul]
      linarith
    rw [hu1_exact]
    have hle1 : g ^ (M - 1) / (geomPoly M g) ^ 2 ≤ g ^ (M - 1) :=
      div_le_self (pow_nonneg hg_pos.le _) (one_le_pow₀ (geomPoly_pos hM1 hg_pos.le))
    have hsq_le1 : (1 - g) ^ 2 ≤ 1 := by nlinarith
    have hle2 : g ^ (M - 1) ≤ ((M : ℝ) + 1) * g ^ (M - 1) / (1 - g) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos h1g_pos)]
      have hM_ge : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
      calc g ^ (M - 1) * (1 - g) ^ 2 ≤ g ^ (M - 1) * 1 :=
            mul_le_mul_of_nonneg_left hsq_le1 (pow_nonneg hg_pos.le _)
        _ = 1 * g ^ (M - 1) := by ring
        _ ≤ ((M : ℝ) + 1) * g ^ (M - 1) :=
            mul_le_mul_of_nonneg_right hM_ge (pow_nonneg hg_pos.le _)
    exact hle1.trans hle2
  · have hkey := uExt_optGridStd_succ_eq_eval_optGammaSeq hd hM hβ0
      (i := iM) (show 1 ≤ iM.val by dsimp [iM]; omega)
    have hiM_succ : iM.val + 1 = M := by dsimp [iM]; omega
    rw [hiM_succ, uExt_M hM1] at hkey
    have hderiv_le : -hFunDeriv M gM ≤ uExt M (optGridStd d M β) iM.val :=
      neg_hFunDeriv_le_of_gammaStar_lt_gMax hd hM1 hβ0 hgM_lt
    have hu1_le_gM : optExpStd d M β ≤ 1 + gM * hFunDeriv M gM - hFun M gM := by
      have hmul := mul_le_mul_of_nonneg_left hderiv_le hgM_Ioo.1.le
      dsimp [gM] at hmul hkey ⊢
      linarith
    have hmono := strictMonoOn_mul_hFunDeriv_sub_hFun hM hgM_Ioo hg_Ioo hgM_lt
    have hu1_le_g : optExpStd d M β ≤ 1 + g * hFunDeriv M g - hFun M g := by linarith
    rw [one_add_mul_hFunDeriv_sub_hFun_eq hM1 hg_pos.le hg_lt1] at hu1_le_g
    refine hu1_le_g.trans ?_
    have hprod : (1 - g) * geomPoly M g = 1 - g ^ M := by
      rw [geomPoly_def]; simpa [mul_comm] using geom_sum_mul_neg g M
    have h1g_le_1gM : 1 - g ≤ 1 - g ^ M := by
      rw [← hprod]
      exact le_mul_of_one_le_right h1g_pos.le (geomPoly_pos hM1 hg_pos.le)
    have hpoly_le_M : geomPoly M g ≤ M := by
      rw [geomPoly_def]
      calc ∑ k ∈ Finset.range M, g ^ k ≤ ∑ _k ∈ Finset.range M, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hg_pos.le hg_lt1.le
        _ = M := by simp
    have hnum_nn : 0 ≤ (M : ℝ) * (1 - g) - 1 + g ^ M := by
      have hm := mul_le_mul_of_nonneg_left hpoly_le_M h1g_pos.le
      linarith [hprod]
    have hnum_le : g ^ M * ((M : ℝ) * (1 - g) - 1 + g ^ M) ≤ ((M : ℝ) + 1) * g ^ (M - 1) := by
      have hpow_le : g ^ M ≤ g ^ (M - 1) := by
        rw [show M = (M - 1) + 1 by omega, pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hg_pos.le _) hg_lt1.le
      have hfac_le : (M : ℝ) * (1 - g) - 1 + g ^ M ≤ (M : ℝ) + 1 := by
        have hgM_le1 : g ^ M ≤ 1 := pow_le_one₀ hg_pos.le hg_lt1.le
        have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        nlinarith
      rw [mul_comm ((M : ℝ) + 1)]
      exact mul_le_mul hpow_le hfac_le hnum_nn (pow_nonneg hg_pos.le _)
    have hden_le : (1 - g) ^ 2 ≤ (1 - g ^ M) ^ 2 :=
      pow_le_pow_left₀ h1g_pos.le h1g_le_1gM 2
    calc g ^ M * ((M : ℝ) * (1 - g) - 1 + g ^ M) / (1 - g ^ M) ^ 2
        ≤ g ^ M * ((M : ℝ) * (1 - g) - 1 + g ^ M) / (1 - g) ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hg_pos.le _) hnum_nn)
            (sq_pos_of_pos h1g_pos) hden_le
      _ ≤ ((M : ℝ) + 1) * g ^ (M - 1) / (1 - g) ^ 2 :=
          div_le_div_of_nonneg_right hnum_le (sq_nonneg _)

/-- Two-sided quantitative control on `optExpStd d M β` in terms of `M` and `gMax d β`. -/
theorem prop_optexp_control {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    (gMax d β) ^ (M - 1) * (1 - gMax d β) ^ 2 / (1 - (gMax d β) ^ M) ^ 2 ≤ optExpStd d M β ∧
      optExpStd d M β ≤ ((M : ℝ) + 1) * (gMax d β) ^ (M - 1) / (1 - gMax d β) ^ 2 := by
  refine ⟨?_, lem_u1_upper_bound hd hM hβ0⟩
  have hlb := optExpStd_ge_div_geomPoly_sq hd hM hβ0
  refine le_trans (le_of_eq ?_) hlb
  set g := gMax d β
  have hg_lt1 : g < 1 := gMax_lt_one hd hβ0
  have hg_pos : 0 < g := (gMin_pos hd hβ0).trans (gMin_lt_gMax_of_pos hd hβ0)
  have hp_pos : 0 < geomPoly M g := by linarith [geomPoly_pos (by omega : 1 ≤ M) hg_pos.le]
  have hprod : (1 - g) * geomPoly M g = 1 - g ^ M := by
    rw [geomPoly_def]; simpa [mul_comm] using geom_sum_mul_neg g M
  have h1g_ne : 1 - g ≠ 0 := (sub_pos.mpr hg_lt1).ne'
  rw [← hprod]
  field_simp [h1g_ne, hp_pos.ne']

/-- Consecutive optimal-grid gap `Δ_k = u_{k+1}^\star - u_k^\star`. -/
noncomputable def optGridGap (d M : ℕ) (β : ℝ) (k : ℕ) : ℝ :=
  uExt M (optGridStd d M β) (k + 1) - uExt M (optGridStd d M β) k

/-- Definitional formula for `optGridGap`. -/
theorem optGridGap_def (d M : ℕ) (β : ℝ) (k : ℕ) :
    optGridGap d M β k =
      uExt M (optGridStd d M β) (k + 1) - uExt M (optGridStd d M β) k := by rfl

/-- Strict positivity `0 < optGridGap d M β k` for `k < M` (`2 ≤ M`). -/
theorem optGridGap_pos {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {k : ℕ} (hk : k < M) :
    0 < optGridGap d M β k := by
  rw [optGridGap_def, sub_pos]
  have hint := optGridStd_mem_uGridInterior hd hM hβ0
  rw [mem_uGridInterior_iff] at hint
  rcases hint with ⟨hs, hb⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [uExt_zero, uExt_succ _ ⟨0, by omega⟩]
    exact (hb ⟨0, by omega⟩).1
  · by_cases hk1 : k + 1 < M
    · have h1 : uExt M (optGridStd d M β) k = optGridStd d M β ⟨k - 1, by omega⟩ := by
        simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] using
          uExt_succ (optGridStd d M β) ⟨k - 1, by omega⟩
      have h2 : uExt M (optGridStd d M β) (k + 1) = optGridStd d M β ⟨k, by omega⟩ :=
        uExt_succ (optGridStd d M β) ⟨k, by omega⟩
      rw [h1, h2]
      exact hs (Fin.mk_lt_mk.mpr (by omega))
    · have hkM : k + 1 = M := by omega
      have h1 : uExt M (optGridStd d M β) k = optGridStd d M β ⟨k - 1, by omega⟩ := by
        simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] using
          uExt_succ (optGridStd d M β) ⟨k - 1, by omega⟩
      rw [hkM, uExt_M (by omega), h1]
      exact (hb ⟨k - 1, by omega⟩).2

/-- General consecutive gap-ratio bounds `γ_{k+2} ≤ Δ_{k+1} / Δ_k ≤ γ_{k+1}` for `1 ≤ k` and
`k + 1 < M`. -/
theorem optGridGap_div_bounds {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k + 1 < M) :
    optGammaSeq d M β ⟨k + 1, hkM⟩ ≤ optGridGap d M β (k + 1) / optGridGap d M β k ∧
      optGridGap d M β (k + 1) / optGridGap d M β k ≤
        optGammaSeq d M β ⟨k, by omega⟩ := by
  have hM1 : 1 ≤ M := by omega
  have hlt : uExt M (optGridStd d M β) k < uExt M (optGridStd d M β) (k + 1) := by
    have := optGridGap_pos hd hM hβ0 (by omega : k < M)
    rw [optGridGap_def] at this; linarith
  obtain ⟨h1, h2⟩ := phiM_div_sub_bounds hd hM1 hβ0 hlt
  have heq1 := uExt_optGridStd_eq_add_phiM hd hM hβ0 (m := (k + 1) + 1) (by omega) (by omega)
  have heq2 := uExt_optGridStd_eq_add_phiM hd hM hβ0 (m := k + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at heq1 heq2
  have hnum : phiM d M β (uExt M (optGridStd d M β) (k + 1)) -
      phiM d M β (uExt M (optGridStd d M β) k) = optGridGap d M β (k + 1) := by
    rw [optGridGap_def]; linarith
  rw [hnum, ← optGridGap_def] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [optGammaSeq_def]; exact h1
  · rw [optGammaSeq_def]; exact h2

/-- Ratio bounds on the final two consecutive grid gaps (`3 ≤ M`):
`γ_M ≤ Δ_{M-1} / Δ_{M-2} ≤ γ_{M-1}`. -/
theorem lemma_delta_ratio {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    optGammaSeq d M β ⟨M - 1, by omega⟩ ≤
        optGridGap d M β (M - 1) / optGridGap d M β (M - 2) ∧
      optGridGap d M β (M - 1) / optGridGap d M β (M - 2) ≤
        optGammaSeq d M β ⟨M - 2, by omega⟩ := by
  have h := optGridGap_div_bounds hd (by omega : 2 ≤ M) hβ0 (k := M - 2) (by omega) (by omega)
  have hk_succ : M - 2 + 1 = M - 1 := by omega
  have hfin : (⟨M - 2 + 1, by omega⟩ : Fin M) = ⟨M - 1, by omega⟩ := Fin.ext hk_succ
  simpa only [hk_succ, hfin] using h

end QuantitativeBounds

end Papers.arxiv_2511_03708
