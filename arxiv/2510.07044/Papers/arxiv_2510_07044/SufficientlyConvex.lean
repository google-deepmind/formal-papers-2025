module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Bernd Zarucha, Peter Jung, Giuseppe
   Caire, "Robustness of Covariance Estimators with Application in Activity Detection",
   arXiv:2510.07044 (v2), https://arxiv.org/abs/2510.07044. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07044.SufficientlyNice

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Robustness of Covariance Estimators for Sufficiently Convex Tuples

Reduction of sufficiently convex generator tuples to sufficiently nice tuples, linear scaling of
the composed continuity/minimizer moduli near `1`, piecewise-linear robustness modulus
$\delta_c(\varepsilon)$, local linearity near zero, and the combined main covariance-robustness
theorem for `arXiv:2510.07044v2`.

## Main declarations

* `Papers.arxiv_2510_07044.convexDelta1`, `Papers.arxiv_2510_07044.convexDelta2`,
  `Papers.arxiv_2510_07044.IsSufficientlyConvexTuple.toSufficientlyNiceTuple`,
  `Papers.arxiv_2510_07044.IsSufficientlyConvexTuple.linear_scaling`: canonical moduli
  $\delta_1(\varepsilon) = 1 - g_1(g(1) + \varepsilon)$ and
  $\delta_2(\varepsilon) = g(1 + \varepsilon) - g(1)$, embedding into sufficiently nice tuples,
  and linear lower bound $\nu \varepsilon M^{-1} \le \delta_1(M^{-1} \delta_2(\varepsilon))$.
* `Papers.arxiv_2510_07044.convexRobustDelta`,
  `Papers.arxiv_2510_07044.convexRobustDelta_le_niceRobustDelta`,
  `Papers.arxiv_2510_07044.opNorm_sub_le_of_convexRobustDelta`,
  `Papers.arxiv_2510_07044.convexRobustDelta_eventually_linear`,
  `Papers.arxiv_2510_07044.exists_linear_error_bound_of_sufficientlyConvex`: explicit
  piecewise-linear robustness modulus $\delta_c(\varepsilon)$, local linearity around `0`, and
  homogeneous perturbation bound $\|X - Z\|_{2 \to 2} \le D \|X - W\|_{2 \to 2}$.
* `Papers.arxiv_2510_07044.covariance_robust`,
  `Papers.arxiv_2510_07044.covariance_robust_convex_linear`: headline robustness theorem for
  sufficiently nice or sufficiently convex scalar generators.

## Source correspondence

* `Sections/proof_sufficiently_convex.tex`:
  `\label{Lemma:tuple_convex}`, `\label{Equation:tuple_convex:homogeinity}`.
* `Sections/result_covariance.tex`:
  `\label{Theorem:covariance_robust}`, `\label{Equation:Theorem:covariance_robust:optimizer}`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_07044

open Filter Matrix Set Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Embedding Sufficiently Convex Tuples into Sufficiently Nice Tuples -/

/-- Canonical continuity modulus $\delta_1(\varepsilon) := 1 - g_1(g(1) + \varepsilon)$ associated
with a sufficiently convex tuple. -/
def convexDelta1 (g g₁ : ℝ → ℝ) (ε : ℝ) : ℝ := 1 - g₁ (g 1 + ε)

@[simp]
theorem convexDelta1_apply (g g₁ : ℝ → ℝ) (ε : ℝ) : convexDelta1 g g₁ ε = 1 - g₁ (g 1 + ε) := by rfl

theorem convexDelta1_def (g g₁ : ℝ → ℝ) : convexDelta1 g g₁ = fun ε ↦ 1 - g₁ (g 1 + ε) := by rfl

/-- Canonical minimizer-stability modulus $\delta_2(\varepsilon) := g(1 + \varepsilon) - g(1)$
associated with a sufficiently convex tuple. -/
def convexDelta2 (g : ℝ → ℝ) (ε : ℝ) : ℝ := g (1 + ε) - g 1

@[simp]
theorem convexDelta2_apply (g : ℝ → ℝ) (ε : ℝ) : convexDelta2 g ε = g (1 + ε) - g 1 := by rfl

theorem convexDelta2_def (g : ℝ → ℝ) : convexDelta2 g = fun ε ↦ g (1 + ε) - g 1 := by rfl

/-- For a sufficiently convex tuple, the left inverse $g_1$ is strictly decreasing on
$[g(1), \infty)$. -/
theorem IsSufficientlyConvexTuple.strictAntiOn_g₁ {g g₁ g₂ : ℝ → ℝ} {ν ε₀ : ℝ}
    (hg : IsSufficientlyConvexTuple g g₁ g₂ ν ε₀) : StrictAntiOn g₁ (Ici (g 1)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hge; push Not at hge
  have hmono := hg.strictAntiOn_Ioc.antitoneOn (hg.g₁_mem hy₁) (hg.g₁_mem hy₂) hge
  rw [hg.g₁_right_inv hy₁, hg.g₁_right_inv hy₂] at hmono
  linarith

/-- For a sufficiently convex tuple, the right inverse $g_2$ is strictly increasing on
$[g(1), \infty)$. -/
theorem IsSufficientlyConvexTuple.strictMonoOn_g₂ {g g₁ g₂ : ℝ → ℝ} {ν ε₀ : ℝ}
    (hg : IsSufficientlyConvexTuple g g₁ g₂ ν ε₀) : StrictMonoOn g₂ (Ici (g 1)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hge; push Not at hge
  have hmono := hg.strictMonoOn_Ici.monotoneOn (hg.g₂_mem hy₂) (hg.g₂_mem hy₁) hge
  rw [hg.g₂_right_inv hy₁, hg.g₂_right_inv hy₂] at hmono
  linarith

private lemma apply_ge_one_of_convex {g g₁ g₂ : ℝ → ℝ} {ν ε₀ : ℝ}
    (hg : IsSufficientlyConvexTuple g g₁ g₂ ν ε₀) {x : ℝ} (hx : 0 < x) : g 1 ≤ g x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact hg.strictAntiOn_Ioc.antitoneOn ⟨hx, hx1⟩ (right_mem_Ioc.mpr zero_lt_one) hx1
  · exact hg.strictMonoOn_Ici.monotoneOn self_mem_Ici hx1.le hx1.le

private lemma one_sub_g₁_le_g₂_sub_one {g g₁ g₂ : ℝ → ℝ} {ν ε₀ : ℝ}
    (hg : IsSufficientlyConvexTuple g g₁ g₂ ν ε₀) {ε : ℝ} (hε : 0 < ε) :
    1 - g₁ (g 1 + ε) ≤ g₂ (g 1 + ε) - 1 := by
  by_contra hgt; push Not at hgt
  set ε₁ : ℝ := 1 - g₁ (g 1 + ε)
  set ε₂ : ℝ := g₂ (g 1 + ε) - 1
  have hy : g 1 ≤ g 1 + ε := by linarith
  have hg₁_lt : g₁ (g 1 + ε) < 1 := by
    simpa [hg.g₁_left_inv (right_mem_Ioc.mpr zero_lt_one)] using
      hg.strictAntiOn_g₁ self_mem_Ici hy (by linarith)
  have hε₁_mem : ε₁ ∈ Ioo 0 1 := ⟨by linarith, by linarith [(hg.g₁_mem hy).1]⟩
  have hg₂_ge : 1 ≤ g₂ (g 1 + ε) := hg.g₂_mem hy
  have hε₂_nn : 0 ≤ ε₂ := by dsimp [ε₂]; linarith
  have heq₁ : g (1 - ε₁) = g 1 + ε := by
    have h1 : 1 - ε₁ = g₁ (g 1 + ε) := by dsimp [ε₁]; ring
    rw [h1, hg.g₁_right_inv hy]
  have heq₂ : g (1 + ε₂) = g 1 + ε := by
    have h2 : 1 + ε₂ = g₂ (g 1 + ε) := by dsimp [ε₂]; ring
    rw [h2, hg.g₂_right_inv hy]
  have hlt_mono : g (1 + ε₂) < g (1 + ε₁) :=
    hg.strictMonoOn_Ici (show (1 : ℝ) ≤ 1 + ε₂ by linarith)
      (show (1 : ℝ) ≤ 1 + ε₁ by linarith [hε₁_mem.1]) (by linarith)
  linarith [hg.symm_bound hε₁_mem]

/-- Every sufficiently convex tuple $(g, g_1, g_2, \nu, \varepsilon_0)$ extends to a sufficiently
nice tuple $(g, g_1, g_2, \delta_1, \delta_2)$ via
$\delta_1(\varepsilon) = 1 - g_1(g(1) + \varepsilon)$ and
$\delta_2(\varepsilon) = g(1 + \varepsilon) - g(1)$. -/
theorem IsSufficientlyConvexTuple.toSufficientlyNiceTuple {g g₁ g₂ : ℝ → ℝ} {ν ε₀ : ℝ}
    (hg : IsSufficientlyConvexTuple g g₁ g₂ ν ε₀) :
    IsSufficientlyNiceTuple g g₁ g₂ (convexDelta1 g g₁) (convexDelta2 g) where
  δ₁_pos ε hε := by
    rw [convexDelta1_apply]
    have hlt := hg.strictAntiOn_g₁ self_mem_Ici (show g 1 ≤ g 1 + ε by linarith) (by linarith)
    rw [hg.g₁_left_inv (right_mem_Ioc.mpr zero_lt_one)] at hlt; linarith
  δ₂_pos ε hε := by
    rw [convexDelta2_apply]
    linarith [hg.strictMonoOn_Ici self_mem_Ici (show (1 : ℝ) ≤ 1 + ε by linarith) (by linarith)]
  g₁_mem := hg.g₁_mem
  g₂_mem := hg.g₂_mem
  tendsto_zero := hg.tendsto_zero
  tendsto_atTop := hg.tendsto_atTop
  continuousOn := hg.continuousOn
  cont_around_one ε x hε hx habs := by
    rw [convexDelta1_apply] at habs
    have hy : g 1 ≤ g 1 + ε := by linarith
    have h_lo : g₁ (g 1 + ε) ≤ x := by linarith [(abs_le.mp habs).1]
    have h_hi : x ≤ g₂ (g 1 + ε) := by
      linarith [(abs_le.mp habs).2, one_sub_g₁_le_g₂_sub_one hg hε]
    have hgx_le : g x ≤ g 1 + ε := by
      rcases le_or_gt x 1 with hx1 | hx1
      · simpa [hg.g₁_right_inv hy] using
          hg.strictAntiOn_Ioc.antitoneOn (hg.g₁_mem hy) ⟨hx, hx1⟩ h_lo
      · simpa [hg.g₂_right_inv hy] using
          hg.strictMonoOn_Ici.monotoneOn hx1.le (hg.g₂_mem hy) h_hi
    exact abs_le.mpr ⟨by linarith [apply_ge_one_of_convex hg hx], by linarith⟩
  explicit_minimizer ε x hε hx hle := by
    rw [convexDelta2_apply] at hle
    have hgx_le : g x ≤ g (1 + ε) := by linarith
    have hx_hi : x ≤ 1 + ε := by
      by_contra hgt; push Not at hgt
      linarith [hg.strictMonoOn_Ici (show (1 : ℝ) ≤ 1 + ε by linarith)
        (show (1 : ℝ) ≤ x by linarith) hgt]
    have hx_lo : 1 - ε ≤ x := by
      rcases le_or_gt 1 ε with hε1 | hε1
      · linarith
      · have hgx_symm := hgx_le.trans (hg.symm_bound ⟨hε, hε1⟩)
        by_contra hlt; push Not at hlt
        linarith [hg.strictAntiOn_Ioc (show x ∈ Ioc 0 1 from ⟨hx, by linarith⟩)
          (show 1 - ε ∈ Ioc 0 1 from ⟨by linarith, by linarith⟩) hlt]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  g₁_eq y hy := by
    refine (IsLeast.csInf_eq (show IsLeast {z ∈ Ioc 0 1 | g z ≤ y} (g₁ y) from
      ⟨⟨hg.g₁_mem hy, (hg.g₁_right_inv hy).le⟩, fun z hz ↦ ?_⟩)).symm
    by_contra hlt; push Not at hlt
    linarith [hg.strictAntiOn_Ioc hz.1 (hg.g₁_mem hy) hlt, hg.g₁_right_inv hy, hz.2]
  g₂_eq y hy := by
    refine (IsGreatest.csSup_eq (show IsGreatest {z ∈ Ici 1 | g z ≤ y} (g₂ y) from
      ⟨⟨hg.g₂_mem hy, (hg.g₂_right_inv hy).le⟩, fun z hz ↦ ?_⟩)).symm
    by_contra hgt; push Not at hgt
    linarith [hg.strictMonoOn_Ici (hg.g₂_mem hy) hz.1 hgt, hg.g₂_right_inv hy, hz.2]

/-- Every sufficiently convex scalar generator is sufficiently nice. -/
theorem IsSufficientlyConvex.toSufficientlyNice {g : ℝ → ℝ} (hg : IsSufficientlyConvex g) :
    IsSufficientlyNice g := by
  rw [isSufficientlyConvex_iff] at hg
  rcases hg with ⟨g₁, g₂, ν, ε₀, hgt⟩
  rw [isSufficientlyNice_iff]
  exact ⟨g₁, g₂, convexDelta1 g g₁, convexDelta2 g, hgt.toSufficientlyNiceTuple⟩

/-! ### 2. Linear Scaling of $\delta_1(M^{-1} \delta_2(\varepsilon))$ Near Zero -/

private lemma nu_mul_apply_sub_le {g g₁ g₂ : ℝ → ℝ} {ν ε₀ : ℝ}
    (hg : IsSufficientlyConvexTuple g g₁ g₂ ν ε₀) {s : ℝ} (hs : s ∈ Ioc 0 ε₀) :
    ν * (g (1 - s) - g 1) ≤ g (1 + s) - g 1 := by
  have hε₀_lt : ε₀ < 1 := hg.ε₀_mem.2
  set φ : ℝ → ℝ := fun t ↦ ν * (g (1 - t) - g 1) - (g (1 + t) - g 1)
  have hcont : ContinuousOn φ (Icc 0 s) := by
    have hc1 : ContinuousOn (fun t : ℝ ↦ g (1 - t)) (Icc 0 s) :=
      hg.continuousOn.comp (continuousOn_const.sub continuousOn_id) fun t ht ↦
        mem_Ioi.mpr (by linarith [ht.2, hs.2])
    have hc2 : ContinuousOn (fun t : ℝ ↦ g (1 + t)) (Icc 0 s) :=
      hg.continuousOn.comp (continuousOn_const.add continuousOn_id) fun t ht ↦
        mem_Ioi.mpr (by linarith [ht.1])
    exact (continuousOn_const.mul (hc1.sub continuousOn_const)).sub (hc2.sub continuousOn_const)
  have hhasDeriv : ∀ t ∈ Ioo 0 s,
      HasDerivAt φ (ν * (deriv g (1 - t) * (0 - 1)) - deriv g (1 + t) * (0 + 1)) t := by
    intro t ht
    have hd1 : DifferentiableAt ℝ g (1 - t) :=
      hg.differentiableOn.differentiableAt (Ioi_mem_nhds (by linarith [ht.2, hs.2]))
    have hd2 : DifferentiableAt ℝ g (1 + t) :=
      hg.differentiableOn.differentiableAt (Ioi_mem_nhds (by linarith [ht.1]))
    have hc1 : HasDerivAt (fun u ↦ g (1 - u)) (deriv g (1 - t) * (0 - 1)) t :=
      hd1.hasDerivAt.comp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    have hc2 : HasDerivAt (fun u ↦ g (1 + u)) (deriv g (1 + t) * (0 + 1)) t :=
      hd2.hasDerivAt.comp t ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
    exact ((hc1.sub_const (g 1)).const_mul ν).sub (hc2.sub_const (g 1))
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 s) hcont
    (fun t ht ↦
      (hhasDeriv t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [(hhasDeriv t ht).deriv]
      have h1mt_mem : Ioc (0 : ℝ) 1 ∈ 𝓝 (1 - t) :=
        Filter.mem_of_superset (Ioo_mem_nhds (by linarith [ht.2, hs.2]) (by linarith [ht.1]))
          Ioo_subset_Ioc_self
      have hd_le : deriv g (1 - t) ≤ 0 := by
        rw [← derivWithin_of_mem_nhds h1mt_mem]
        exact hg.strictAntiOn_Ioc.antitoneOn.derivWithin_nonpos
      have hd_neg : deriv g (1 - t) < 0 := lt_of_le_of_ne hd_le
        (hg.deriv_ne_zero (by linarith [ht.2, hs.2]) (by linarith [ht.1]))
      have hrat := hg.deriv_ratio_ge ⟨ht.1, ht.2.le.trans hs.2⟩
      have hrat' : ν ≤ deriv g (1 + t) / (-deriv g (1 - t)) := by
        simpa [div_neg, neg_div] using hrat
      have hmul := (le_div_iff₀ (neg_pos.mpr hd_neg)).mp hrat'
      linarith
  have hle := hanti (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1.le
  dsimp only [φ] at hle
  simp only [sub_zero, add_zero] at hle
  linarith

/-- For any sufficiently convex tuple $(g, g_1, g_2, \nu, \varepsilon_0)$, the derivative-ratio
lower bound satisfies $\nu \le 1$. -/
theorem IsSufficientlyConvexTuple.nu_le_one {g g₁ g₂ : ℝ → ℝ} {ν ε₀ : ℝ}
    (hg : IsSufficientlyConvexTuple g g₁ g₂ ν ε₀) : ν ≤ 1 := by
  have hε₀_pos : 0 < ε₀ := hg.ε₀_mem.1
  have hε₀_lt : ε₀ < 1 := hg.ε₀_mem.2
  have h1 := nu_mul_apply_sub_le hg ⟨hε₀_pos, le_rfl⟩
  have hsymm := hg.symm_bound hg.ε₀_mem
  have hpos : 0 < g (1 - ε₀) - g 1 := by
    have hlt := hg.strictAntiOn_Ioc (show 1 - ε₀ ∈ Ioc 0 1 from ⟨by linarith, by linarith⟩)
      (right_mem_Ioc.mpr zero_lt_one) (by linarith)
    linarith
  exact le_of_mul_le_mul_right
    (show ν * (g (1 - ε₀) - g 1) ≤ 1 * (g (1 - ε₀) - g 1) by linarith) hpos

/-- Linear scaling bound $\nu \varepsilon M^{-1} \le \delta_1(M^{-1} \delta_2(\varepsilon))$ for
all $\varepsilon \in (0, \varepsilon_0 M]$. -/
theorem IsSufficientlyConvexTuple.linear_scaling {M : ℕ} [NeZero M] {g g₁ g₂ : ℝ → ℝ} {ν ε₀ : ℝ}
    (hg : IsSufficientlyConvexTuple g g₁ g₂ ν ε₀) {ε : ℝ} (hε : ε ∈ Ioc 0 (ε₀ * (M : ℝ))) :
    ν * ε * (M : ℝ)⁻¹ ≤ convexDelta1 g g₁ ((M : ℝ)⁻¹ * convexDelta2 g ε) := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))
  have hM_inv_le_one : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM_ge_one
  set w : ℝ := (M : ℝ)⁻¹ * ε
  have hw_pos : 0 < w := mul_pos (inv_pos.mpr hM_pos) hε.1
  have hw_le : w ≤ ε₀ := by
    calc w ≤ (M : ℝ)⁻¹ * (ε₀ * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hε.2 (inv_nonneg.mpr hM_pos.le)
      _ = ε₀ := by field_simp
  have hν_pos : 0 < ν := hg.ν_pos
  have hν_le : ν ≤ 1 := hg.nu_le_one
  have hs_mem : ν * w ∈ Ioc 0 ε₀ := ⟨mul_pos hν_pos hw_pos,
    (mul_le_of_le_one_left hw_pos.le hν_le).trans hw_le⟩
  have hmvt := nu_mul_apply_sub_le hg hs_mem
  have hconv1 : g (1 + ν * w) ≤ (1 - ν) * g 1 + ν * g (1 + w) := by
    have hc := hg.convexOn_Ici.2 self_mem_Ici (show (1 : ℝ) ≤ 1 + w by linarith)
      (sub_nonneg.mpr hν_le) hν_pos.le (by ring)
    have hcomb : (1 - ν) • (1 : ℝ) + ν • (1 + w) = 1 + ν * w := by simp only [smul_eq_mul]; ring
    rw [hcomb] at hc; simpa only [smul_eq_mul] using hc
  have hle_w : g (1 - ν * w) ≤ g (1 + w) := by
    have hmul : ν * (g (1 - ν * w) - g 1) ≤ ν * (g (1 + w) - g 1) := by linarith
    linarith [le_of_mul_le_mul_left hmul hν_pos]
  have hconv2 : g (1 + w) ≤ g 1 + (M : ℝ)⁻¹ * convexDelta2 g ε := by
    have hc := hg.convexOn_Ici.2 self_mem_Ici (show (1 : ℝ) ≤ 1 + ε by linarith [hε.1])
      (sub_nonneg.mpr hM_inv_le_one) (inv_nonneg.mpr hM_pos.le) (by ring)
    have hcomb : (1 - (M : ℝ)⁻¹) • (1 : ℝ) + (M : ℝ)⁻¹ • (1 + ε) = 1 + w := by
      simp only [smul_eq_mul, w]; ring
    rw [hcomb] at hc; simp only [smul_eq_mul] at hc
    rw [convexDelta2_apply]; linarith
  have h1m_mem : 1 - ν * w ∈ Ioc 0 1 :=
    ⟨by linarith [hs_mem.2, hg.ε₀_mem.2], by linarith [hs_mem.1]⟩
  have hy_lo : g 1 ≤ g (1 - ν * w) := apply_ge_one_of_convex hg h1m_mem.1
  have hy_hi : g 1 ≤ g 1 + (M : ℝ)⁻¹ * convexDelta2 g ε := by linarith
  have hg₁_anti := hg.strictAntiOn_g₁.antitoneOn hy_lo hy_hi (hle_w.trans hconv2)
  rw [hg.g₁_left_inv h1m_mem] at hg₁_anti
  rw [convexDelta1_apply]
  have hw_eq : ν * ε * (M : ℝ)⁻¹ = ν * w := by dsimp [w]; ring
  linarith

/-! ### 3. Piecewise-Linear Robustness Modulus and Local Linearity -/

section ConvexRobustness

variable {M : ℕ} [NeZero M]

/-- Explicit piecewise-linear robustness modulus $\delta_c(\varepsilon)$ for a sufficiently convex
tuple $(g, g_1, g_2, \nu, \varepsilon_0)$, target $X \in \mathbb{HPD}^M$,
$0 < \beta < \lambda_1(X)$, and $\eta > 0$. -/
def convexRobustDelta (g g₁ g₂ : ℝ → ℝ) (ν ε₀ : ℝ) {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef)
    (β η ε : ℝ) : ℝ :=
  let r := Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β))
  let r_inv := Real.sqrt ((hX.isHermitian.maxEigenvalue + β) / (hX.isHermitian.minEigenvalue - β))
  min
    (min
      ((ν * (M : ℝ)⁻¹ / 2) * (hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue) *
        ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β)) *
        (g₁ (g 1 + η) / g₂ (g 1 + η)) * ε)
      ((1 / 2 : ℝ) * ε))
    (min
      (min
        (ε₀ * (M : ℝ) * hX.isHermitian.maxEigenvalue *
          (g₂ (g 1 + η) / g₁ (g 1 + η)) * r_inv)
        (hX.isHermitian.minEigenvalue * r * (1 - g₁ (g 1 + η / (M : ℝ)))))
      (min
        (hX.isHermitian.minEigenvalue * r * (1 - g₁ (g (1 + ε₀))))
        β))

theorem convexRobustDelta_def (g g₁ g₂ : ℝ → ℝ) (ν ε₀ : ℝ) {X : Matrix (Fin M) (Fin M) ℂ}
    (hX : X.PosDef) (β η ε : ℝ) :
    convexRobustDelta g g₁ g₂ ν ε₀ hX β η ε =
      let r := Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β))
      let r_inv :=
        Real.sqrt ((hX.isHermitian.maxEigenvalue + β) / (hX.isHermitian.minEigenvalue - β))
      min
        (min
          ((ν * (M : ℝ)⁻¹ / 2) * (hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue) *
            ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β)) *
            (g₁ (g 1 + η) / g₂ (g 1 + η)) * ε)
          ((1 / 2 : ℝ) * ε))
        (min
          (min
            (ε₀ * (M : ℝ) * hX.isHermitian.maxEigenvalue *
              (g₂ (g 1 + η) / g₁ (g 1 + η)) * r_inv)
            (hX.isHermitian.minEigenvalue * r * (1 - g₁ (g 1 + η / (M : ℝ)))))
          (min
            (hX.isHermitian.minEigenvalue * r * (1 - g₁ (g (1 + ε₀))))
            β)) := by rfl

/-- Positivity of `convexRobustDelta` for $0 < \beta < \lambda_1(X)$, $\eta > 0$, and
$\varepsilon > 0$. -/
theorem convexRobustDelta_pos {g g₁ g₂ : ℝ → ℝ} {ν ε₀ : ℝ}
    (hg : IsSufficientlyConvexTuple g g₁ g₂ ν ε₀) {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef)
    {β η ε : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < hX.isHermitian.minEigenvalue)
    (hη : 0 < η) (hε : 0 < ε) :
    0 < convexRobustDelta g g₁ g₂ ν ε₀ hX β η ε := by
  rw [convexRobustDelta_def]
  have hnice := hg.toSufficientlyNiceTuple
  have hX_min := hX.minEigenvalue_pos
  have hX_max := lt_of_lt_of_le hX_min hX.isHermitian.minEigenvalue_le_maxEigenvalue
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hsub : 0 < hX.isHermitian.minEigenvalue - β := sub_pos.mpr hβ_lt
  have hadd : 0 < hX.isHermitian.maxEigenvalue + β := add_pos hX_max hβ_pos
  have hr : 0 < Real.sqrt ((hX.isHermitian.minEigenvalue - β) /
      (hX.isHermitian.maxEigenvalue + β)) := Real.sqrt_pos.mpr (div_pos hsub hadd)
  have hr_inv : 0 < Real.sqrt ((hX.isHermitian.maxEigenvalue + β) /
      (hX.isHermitian.minEigenvalue - β)) := Real.sqrt_pos.mpr (div_pos hadd hsub)
  have hy : g 1 ≤ g 1 + η := by linarith
  have hg₁ : 0 < g₁ (g 1 + η) := (hg.g₁_mem hy).1
  have hg₂ : 0 < g₂ (g 1 + η) := lt_of_lt_of_le zero_lt_one (hg.g₂_mem hy)
  have hν : 0 < ν := hg.ν_pos
  have hε₀ : 0 < ε₀ := hg.ε₀_mem.1
  have hd4 : 0 < 1 - g₁ (g 1 + η / (M : ℝ)) := hnice.δ₁_pos (div_pos hη hM)
  have hd5 : 0 < 1 - g₁ (g (1 + ε₀)) := by
    have hlt := hg.strictAntiOn_g₁ self_mem_Ici
      (apply_ge_one_of_convex hg (show 0 < 1 + ε₀ by linarith))
      (hg.strictMonoOn_Ici self_mem_Ici (show (1 : ℝ) ≤ 1 + ε₀ by linarith) (by linarith))
    rw [hg.g₁_left_inv (right_mem_Ioc.mpr zero_lt_one)] at hlt; linarith
  exact lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) hβ_pos))

/-- Pointwise dominance $\delta_c(\varepsilon) \le \delta(\varepsilon)$ for $\varepsilon > 0$,
relating `convexRobustDelta` to `niceRobustDelta` with $\delta_1, \delta_2$. -/
theorem convexRobustDelta_le_niceRobustDelta {g g₁ g₂ : ℝ → ℝ} {ν ε₀ : ℝ}
    (hg : IsSufficientlyConvexTuple g g₁ g₂ ν ε₀) {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef)
    {β η ε : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < hX.isHermitian.minEigenvalue)
    (hη : 0 < η) (hε : 0 < ε) :
    convexRobustDelta g g₁ g₂ ν ε₀ hX β η ε ≤
      niceRobustDelta g g₁ g₂ (convexDelta1 g g₁) (convexDelta2 g) hX β η ε := by
  rw [convexRobustDelta_def, niceRobustDelta_def]
  set r : ℝ := Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β))
  set r_inv : ℝ :=
    Real.sqrt ((hX.isHermitian.maxEigenvalue + β) / (hX.isHermitian.minEigenvalue - β))
  have hX_min := hX.minEigenvalue_pos
  have hX_max := lt_of_lt_of_le hX_min hX.isHermitian.minEigenvalue_le_maxEigenvalue
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hM_inv_le_one : (M : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)))
  have hsub : 0 < hX.isHermitian.minEigenvalue - β := sub_pos.mpr hβ_lt
  have hadd : 0 < hX.isHermitian.maxEigenvalue + β := add_pos hX_max hβ_pos
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hsub hadd)
  have hrr_eq : r * r = (hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β) :=
    Real.mul_self_sqrt (div_pos hsub hadd).le
  have hy : g 1 ≤ g 1 + η := by linarith
  have hg₁ : 0 < g₁ (g 1 + η) := (hg.g₁_mem hy).1
  have hg₂ : 0 < g₂ (g 1 + η) := lt_of_lt_of_le zero_lt_one (hg.g₂_mem hy)
  set u : ℝ := (1 / (2 * hX.isHermitian.maxEigenvalue)) * r * (g₁ (g 1 + η) / g₂ (g 1 + η)) * ε
  have hu_pos : 0 < u := by positivity
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · rcases le_or_gt u (ε₀ * (M : ℝ)) with hu_le | hu_gt
    · have hlin := mul_le_mul_of_nonneg_left (hg.linear_scaling ⟨hu_pos, hu_le⟩)
        (mul_nonneg hX_min.le hr_pos.le)
      refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
      refine le_trans ?_ hlin
      apply le_of_eq
      dsimp only [u]
      calc (ν * (M : ℝ)⁻¹ / 2) * (hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue) *
            ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β)) *
            (g₁ (g 1 + η) / g₂ (g 1 + η)) * ε
          = (ν * (M : ℝ)⁻¹ / 2) * (hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue) *
              (r * r) * (g₁ (g 1 + η) / g₂ (g 1 + η)) * ε := by rw [hrr_eq]
        _ = hX.isHermitian.minEigenvalue * r *
              (ν * ((1 / (2 * hX.isHermitian.maxEigenvalue)) * r *
                (g₁ (g 1 + η) / g₂ (g 1 + η)) * ε) * (M : ℝ)⁻¹) := by ring
    · have hε₀M_pos : 0 < ε₀ * (M : ℝ) := mul_pos hg.ε₀_mem.1 hM_pos
      have hmono_u : g (1 + ε₀ * (M : ℝ)) < g (1 + u) :=
        hg.strictMonoOn_Ici (show (1 : ℝ) ≤ 1 + ε₀ * M by linarith)
          (show (1 : ℝ) ≤ 1 + u by linarith) (by linarith)
      have hconv_u : g (1 + ε₀) ≤ g 1 + (M : ℝ)⁻¹ * (g (1 + ε₀ * (M : ℝ)) - g 1) := by
        have hc := hg.convexOn_Ici.2 self_mem_Ici
          (show (1 : ℝ) ≤ 1 + ε₀ * M by linarith)
          (sub_nonneg.mpr hM_inv_le_one) (inv_nonneg.mpr hM_pos.le) (by ring)
        have hcomb : (1 - (M : ℝ)⁻¹) • (1 : ℝ) + (M : ℝ)⁻¹ • (1 + ε₀ * (M : ℝ)) = 1 + ε₀ := by
          simp only [smul_eq_mul]; field_simp; ring
        rw [hcomb] at hc; simp only [smul_eq_mul] at hc; linarith
      have hg_le : g (1 + ε₀) ≤ g 1 + (M : ℝ)⁻¹ * convexDelta2 g u := by
        rw [convexDelta2_apply]
        have hm := mul_le_mul_of_nonneg_left hmono_u.le (inv_nonneg.mpr hM_pos.le)
        linarith
      have hy_ε₀ : g 1 ≤ g (1 + ε₀) :=
        apply_ge_one_of_convex hg (show 0 < 1 + ε₀ by linarith [hg.ε₀_mem.1])
      have hg₁_le := hg.strictAntiOn_g₁.antitoneOn hy_ε₀ (hy_ε₀.trans hg_le) hg_le
      have hc5 : hX.isHermitian.minEigenvalue * r * (1 - g₁ (g (1 + ε₀))) ≤
          hX.isHermitian.minEigenvalue * r * convexDelta1 g g₁ ((M : ℝ)⁻¹ * convexDelta2 g u) :=
        mul_le_mul_of_nonneg_left (by rw [convexDelta1_apply]; linarith) (by positivity)
      exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans hc5))
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

/-- Quantitative estimation-error bound for sufficiently convex tuples using
$\delta_c(\varepsilon)$. -/
theorem opNorm_sub_le_of_convexRobustDelta {g g₁ g₂ : ℝ → ℝ} {ν ε₀ : ℝ}
    (hg : IsSufficientlyConvexTuple g g₁ g₂ ν ε₀) {H : Set (Matrix (Fin M) (Fin M) ℂ)}
    (hH_sub : H ⊆ {A | A.PosDef}) {X W Z : Matrix (Fin M) (Fin M) ℂ} (hX_mem : X ∈ H)
    (hW : W.PosDef) {β η ε : ℝ} (hβ_pos : 0 < β)
    (hβ_lt : β < (hH_sub hX_mem).isHermitian.minEigenvalue) (hη : 0 < η) (hε : 0 < ε)
    (hWX : ‖W - X‖ ≤ convexRobustDelta g g₁ g₂ ν ε₀ (hH_sub hX_mem) β η ε)
    (hZ_mem : Z ∈ H) (hZ_min : IsMinOn (fun Z' ↦ covEstimatorObj g Z' W) H Z) : ‖X - Z‖ ≤ ε :=
  opNorm_sub_le_of_niceRobustDelta hg.toSufficientlyNiceTuple hH_sub hX_mem hW hβ_pos hβ_lt hη hε
    (hWX.trans (convexRobustDelta_le_niceRobustDelta hg (hH_sub hX_mem) hβ_pos hβ_lt hη hε))
    hZ_mem hZ_min

/-- Local linearity of `convexRobustDelta` in a neighborhood $(0, r)$ of $0$. -/
theorem convexRobustDelta_eventually_linear {g g₁ g₂ : ℝ → ℝ} {ν ε₀ : ℝ}
    (hg : IsSufficientlyConvexTuple g g₁ g₂ ν ε₀) {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef)
    {β η : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < hX.isHermitian.minEigenvalue) (hη : 0 < η) :
    ∃ c > 0, ∃ r > 0, ∀ ε ∈ Ioo 0 r, convexRobustDelta g g₁ g₂ ν ε₀ hX β η ε = c * ε := by
  set sq : ℝ := Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β))
  set sq_inv : ℝ :=
    Real.sqrt ((hX.isHermitian.maxEigenvalue + β) / (hX.isHermitian.minEigenvalue - β))
  set c₁ : ℝ := (ν * (M : ℝ)⁻¹ / 2) *
    (hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue) *
    ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β)) *
    (g₁ (g 1 + η) / g₂ (g 1 + η))
  set c : ℝ := min c₁ (1 / 2)
  set C : ℝ := min
    (min (ε₀ * (M : ℝ) * hX.isHermitian.maxEigenvalue * (g₂ (g 1 + η) / g₁ (g 1 + η)) * sq_inv)
      (hX.isHermitian.minEigenvalue * sq * (1 - g₁ (g 1 + η / (M : ℝ)))))
    (min (hX.isHermitian.minEigenvalue * sq * (1 - g₁ (g (1 + ε₀)))) β)
  have hd1 := convexRobustDelta_pos hg hX hβ_pos hβ_lt hη zero_lt_one
  rw [convexRobustDelta_def] at hd1
  have hc_pos : 0 < c := by
    have hleft : 0 < min (c₁ * 1) ((1 / 2 : ℝ) * 1) := lt_of_lt_of_le hd1 (min_le_left _ _)
    simpa [c] using hleft
  have hC_pos : 0 < C := lt_of_lt_of_le hd1 (min_le_right _ _)
  refine ⟨c, hc_pos, C / c, div_pos hC_pos hc_pos, fun ε hε ↦ ?_⟩
  rw [convexRobustDelta_def]
  have hmin_lin : min (c₁ * ε) ((1 / 2 : ℝ) * ε) = c * ε :=
    (min_mul_of_nonneg c₁ (1 / 2) hε.1.le).symm
  have hle_C : c * ε ≤ C := ((lt_div_iff₀' hc_pos).mp hε.2).le
  exact (min_eq_left (hmin_lin.trans_le hle_C)).trans hmin_lin

/-- Homogeneous small-perturbation error bound: for sufficiently small $\|W - X\|_{2 \to 2}$,
every minimizer $Z \in \mathcal{H}$ satisfies $\|X - Z\|_{2 \to 2} \le D \|X - W\|_{2 \to 2}$. -/
theorem exists_linear_error_bound_of_sufficientlyConvex {g g₁ g₂ : ℝ → ℝ} {ν ε₀ : ℝ}
    (hg : IsSufficientlyConvexTuple g g₁ g₂ ν ε₀) {H : Set (Matrix (Fin M) (Fin M) ℂ)}
    (hH_sub : H ⊆ {A | A.PosDef}) {X : Matrix (Fin M) (Fin M) ℂ} (hX_mem : X ∈ H) :
    ∃ D > 0, ∃ r₀ > 0, ∀ W : Matrix (Fin M) (Fin M) ℂ, W.PosDef → ‖W - X‖ < r₀ →
      ∀ Z ∈ H, IsMinOn (fun Z' ↦ covEstimatorObj g Z' W) H Z → ‖X - Z‖ ≤ D * ‖X - W‖ := by
  set hX : X.PosDef := hH_sub hX_mem
  set β : ℝ := hX.isHermitian.minEigenvalue / 2
  have hβ_pos : 0 < β := half_pos hX.minEigenvalue_pos
  have hβ_lt : β < hX.isHermitian.minEigenvalue := half_lt_self hX.minEigenvalue_pos
  obtain ⟨c, hc_pos, r, hr_pos, hlin⟩ :=
    convexRobustDelta_eventually_linear hg hX hβ_pos hβ_lt zero_lt_one
  refine ⟨c⁻¹, inv_pos.mpr hc_pos, c * r, mul_pos hc_pos hr_pos,
    fun W hW hWX Z hZ_mem hZ_min ↦ ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg (X - W)) with h0 | hpos
  · rw [← h0, mul_zero]
    have hWX0 : ‖W - X‖ = 0 := by rw [norm_sub_rev, ← h0]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact opNorm_sub_le_of_convexRobustDelta hg hH_sub hX_mem hW hβ_pos hβ_lt zero_lt_one hε
      (by rw [hWX0]; exact (convexRobustDelta_pos hg hX hβ_pos hβ_lt zero_lt_one hε).le)
      hZ_mem hZ_min
  · set ε : ℝ := c⁻¹ * ‖X - W‖
    have hε_pos : 0 < ε := mul_pos (inv_pos.mpr hc_pos) hpos
    have hε_lt : ε < r := by
      have hXW_lt : ‖X - W‖ < c * r := by rwa [norm_sub_rev]
      calc c⁻¹ * ‖X - W‖ < c⁻¹ * (c * r) := mul_lt_mul_of_pos_left hXW_lt (inv_pos.mpr hc_pos)
        _ = r := inv_mul_cancel_left₀ hc_pos.ne' r
    have hδ_eq : convexRobustDelta g g₁ g₂ ν ε₀ hX β 1 ε = ‖W - X‖ := by
      rw [hlin ε ⟨hε_pos, hε_lt⟩, show c * (c⁻¹ * ‖X - W‖) = ‖X - W‖ from
        mul_inv_cancel_left₀ hc_pos.ne' _, norm_sub_rev]
    exact opNorm_sub_le_of_convexRobustDelta hg hH_sub hX_mem hW hβ_pos hβ_lt zero_lt_one hε_pos
      hδ_eq.symm.le hZ_mem hZ_min

/-! ### 4. Main Robustness Theorems for Covariance Estimation -/

/-- Main robustness theorem for spectral covariance estimators: if $g$ is sufficiently nice or
sufficiently convex, $\mathcal{H} \subseteq \mathbb{HPD}^M$ is closed in $\mathbb{HPD}^M$, and
$X \in \mathcal{H}$, there exists $\delta : (0, \infty) \to (0, \infty)$ such that whenever
$W \in \mathbb{HPD}^M$ satisfies $\|W - X\|_{2 \to 2} \le \delta(\varepsilon)$, minimizers of
$Z \mapsto f(Z, W)$ on $\mathcal{H}$ exist and every minimizer satisfies
$\|X - Z\|_{2 \to 2} \le \varepsilon$. -/
theorem covariance_robust {g : ℝ → ℝ} (hg : IsSufficientlyNice g ∨ IsSufficientlyConvex g)
    {H : Set (Matrix (Fin M) (Fin M) ℂ)} (hH_sub : H ⊆ {A | A.PosDef})
    (hH_closed : IsClosed ((Subtype.val : {A : Matrix (Fin M) (Fin M) ℂ | A.PosDef} → _) ⁻¹' H))
    {X : Matrix (Fin M) (Fin M) ℂ} (hX_mem : X ∈ H) :
    ∃ δ : ℝ → ℝ, (∀ ε > 0, 0 < δ ε) ∧
      ∀ ε > 0, ∀ W : Matrix (Fin M) (Fin M) ℂ, W.PosDef → ‖W - X‖ ≤ δ ε →
        (∃ Z ∈ H, IsMinOn (fun Z' ↦ covEstimatorObj g Z' W) H Z) ∧
        ∀ Z ∈ H, IsMinOn (fun Z' ↦ covEstimatorObj g Z' W) H Z → ‖X - Z‖ ≤ ε := by
  have hnice : IsSufficientlyNice g := hg.elim id IsSufficientlyConvex.toSufficientlyNice
  rw [isSufficientlyNice_iff] at hnice
  rcases hnice with ⟨g₁, g₂, δ₁, δ₂, hgt⟩
  exact exists_robust_modulus_of_sufficientlyNice hgt hH_sub hH_closed hX_mem
    (half_pos (hH_sub hX_mem).minEigenvalue_pos) (half_lt_self (hH_sub hX_mem).minEigenvalue_pos)
    zero_lt_one

/-- Linear-around-zero refinement of `covariance_robust` when $g$ is sufficiently convex: the
robustness modulus $\delta$ can be chosen strictly positive and linear on an open interval
$(0, r)$. -/
theorem covariance_robust_convex_linear {g : ℝ → ℝ} (hg : IsSufficientlyConvex g)
    {H : Set (Matrix (Fin M) (Fin M) ℂ)} (hH_sub : H ⊆ {A | A.PosDef})
    (hH_closed : IsClosed ((Subtype.val : {A : Matrix (Fin M) (Fin M) ℂ | A.PosDef} → _) ⁻¹' H))
    {X : Matrix (Fin M) (Fin M) ℂ} (hX_mem : X ∈ H) :
    ∃ δ : ℝ → ℝ, (∀ ε > 0, 0 < δ ε) ∧
      (∃ c > 0, ∃ r > 0, ∀ ε ∈ Ioo 0 r, δ ε = c * ε) ∧
      ∀ ε > 0, ∀ W : Matrix (Fin M) (Fin M) ℂ, W.PosDef → ‖W - X‖ ≤ δ ε →
        (∃ Z ∈ H, IsMinOn (fun Z' ↦ covEstimatorObj g Z' W) H Z) ∧
        ∀ Z ∈ H, IsMinOn (fun Z' ↦ covEstimatorObj g Z' W) H Z → ‖X - Z‖ ≤ ε := by
  rw [isSufficientlyConvex_iff] at hg
  rcases hg with ⟨g₁, g₂, ν, ε₀, hgt⟩
  set hX : X.PosDef := hH_sub hX_mem
  set β : ℝ := hX.isHermitian.minEigenvalue / 2
  have hβ_pos : 0 < β := half_pos hX.minEigenvalue_pos
  have hβ_lt : β < hX.isHermitian.minEigenvalue := half_lt_self hX.minEigenvalue_pos
  refine ⟨fun ε ↦ convexRobustDelta g g₁ g₂ ν ε₀ hX β 1 ε,
    fun _ hε ↦ convexRobustDelta_pos hgt hX hβ_pos hβ_lt zero_lt_one hε,
    convexRobustDelta_eventually_linear hgt hX hβ_pos hβ_lt zero_lt_one,
    fun _ hε _ hW hWX ↦
      ⟨exists_covEstimator_minimizer hgt.toSufficientlyNiceTuple hH_sub hH_closed ⟨X, hX_mem⟩ hW,
        fun _ hZ_mem hZ_min ↦ opNorm_sub_le_of_convexRobustDelta hgt hH_sub hX_mem hW hβ_pos hβ_lt
          zero_lt_one hε hWX hZ_mem hZ_min⟩⟩

end ConvexRobustness

end Papers.arxiv_2510_07044
