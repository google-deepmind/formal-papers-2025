module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoonbok Lee, Łukasz Pańkowski,
   "Universality of the zeta function in short intervals", arXiv:2502.15364 (v1),
   https://arxiv.org/abs/2502.15364, DOI: https://doi.org/10.1007/s11139-025-01144-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.Basic
public import PaperLib.NumberTheory.SelbergDelange.DivisorPower

import PaperLib.Analysis.Complex.DiskSpace.Bergman
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Foundational Definitions for Short-Interval Universality of the Riemann Zeta Function

This module establishes the shared geometric, analytic, and equidistribution definitions and
foundational API for the short-interval universality theorems of Yoonbok Lee and Łukasz Pańkowski
(`arXiv:2502.15364v1`, *The Ramanujan Journal* (2025)):

* **Right half of the critical strip (`critStrip`)**: the open vertical strip
  $\mathcal{U} = \{s \in \mathbb{C} : \frac{1}{2} < \mathrm{Re}(s) < 1\}$, closed-disc inclusion
  characterizations for $D_r(s_0) = \overline{B}(s_0, r) \subseteq \mathcal{U}$, connected
  complement of closed discs, and concentric disc enlargement `enlargedDiscRadius`
  staying strictly inside $\mathcal{U}$.
* **Horizontal-continuation logarithm (`riemannZetaLog`)**: canonical continuation of
  $\log \zeta(s)$ leftward from $\sigma = 2$ via
  $\mathcal{L}_\zeta(2 + i \mathrm{Im}(s)) -
  \int_{\mathrm{Re}(s)}^2 (\zeta'/\zeta)(u + i \mathrm{Im}(s))\,\mathrm{d}u$,
  matching `Complex.logRiemannZeta` on $\mathrm{Re}(s) > 1$ and defining a holomorphic branch of
  $\log \zeta$ on every zero-free open half-strip avoiding $s = 1$.
* **Euler prime-factor logarithm & power series**: principal-branch identity
  $\log((1 - w)^{-1}) = -\log(1 - w) = \sum_{k=1}^\infty w^k / k$ for $\|w\| < 1$, specialized to
  $w = e(-\theta)\,p^{-s}$ for primes $p$ and $\mathrm{Re}(s) > 0$.
* **Supremum & short-interval density guards**: equivalence between `sSup` over nonempty compact
  subsets $K \subseteq \mathcal{U}$ and pointwise uniform bounds, together with boundedness in
  $[0, 1]$ of normalized short-interval Lebesgue measures for `Filter.liminf` and `Filter.limsup`.
* **Bergman $L^2$-to-pointwise disc bound**: area mean-value inequality
  $|h(z_0)|^2 \le (\pi \rho^2)^{-1} \iint_{|z - z_0| \le \rho} |h(z)|^2\,\mathrm{d}A(z)$ and its
  sub-disc corollary $\pi (R - r)^2 \max_{s \in D_r(s_0)} |h(s)|^2 \le \iint_{D_R(s_0)} |h|^2$.
* **Jordan measurability, short-interval uniform distribution mod $1$, and phase-alignment sets**:
  `unitCube`, `fractVec`, `MemModOne`, `IsJordanMeasurable`, `IsUnifDistModOneShort`,
  `phaseAlignSet`, and `phaseTorusSet`.

## Main declarations

* `critStrip`, `closedBall_subset_critStrip_iff`, `enlargedDiscRadius`,
  `isConnected_compl_closedBall`
* `riemannZetaLog`, `riemannZetaLog_eq_logRiemannZeta`,
  `differentiableOn_riemannZetaLog_of_zeroFree`, `exp_riemannZetaLog_of_zeroFree`
* `clog_inv_one_sub_eq_neg_clog`, `hasSum_prime_eulerLog`
* `sSup_norm_sub_lt_iff_of_continuousOn`, `norm_sq_le_inv_pi_mul_sq_setIntegral_closedBall`,
  `pi_mul_sub_sq_mul_norm_sq_le_setIntegral_closedBall`
* `IsJordanMeasurable`, `IsUnifDistModOneShort`, `phaseAlignSet`, `phaseTorusSet`

## Source correspondence

* `main.tex`, Section 1 (lines 59–62): `critStrip`
  ($\mathcal{U}$) and `Metric.closedBall s₀ r` ($D_r(s_0)$).
* `main.tex`, Section 2 (`\eqref{def C delta}`, lines 184–188, and
  short-interval uniform distribution mod $1$, lines 210–214): `phaseAlignSet`,
  `phaseTorusSet`, `IsJordanMeasurable`, and `IsUnifDistModOneShort`.
* `main.tex`, Section 3 (lines 284–288):
  `norm_sq_le_inv_pi_mul_sq_setIntegral_closedBall` and
  `pi_mul_sub_sq_mul_norm_sq_le_setIntegral_closedBall`.

## Formalization notes

* `enlargedDiscRadius` refines the auxiliary proof radius at line 234 of `arXiv:2502.15364v1` so
  that $D_R(s_0) \subseteq \mathcal{U}$ holds for all closed discs $D_r(s_0) \subseteq \mathcal{U}$,
  including centers near $\mathrm{Re}(s_0) = 1$.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology

namespace Papers.arxiv_2502_15364

/-! ### 1. Right Half of the Critical Strip and Closed-Disc Geometry -/

/-- The open right half of the critical strip
$\mathcal{U} = \{s \in \mathbb{C} : \frac{1}{2} < \mathrm{Re}(s) < 1\}$. -/
def critStrip : Set ℂ :=
  {s : ℂ | 1 / 2 < s.re ∧ s.re < 1}

/-- Definitional expansion of `critStrip`. -/
theorem critStrip_def : critStrip = {s : ℂ | 1 / 2 < s.re ∧ s.re < 1} := by
  rfl

@[simp, grind =]
theorem mem_critStrip {s : ℂ} : s ∈ critStrip ↔ 1 / 2 < s.re ∧ s.re < 1 := by
  rfl

/-- `critStrip` is an open subset of $\mathbb{C}$. -/
theorem isOpen_critStrip : IsOpen critStrip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

/-- `critStrip` is convex over $\mathbb{R}$. -/
theorem convex_critStrip : Convex ℝ critStrip := by
  have h1 : Convex ℝ {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    convex_halfSpace_gt Complex.reLm.isLinear (1 / 2)
  have h2 : Convex ℝ {s : ℂ | s.re < (1 : ℝ)} :=
    convex_halfSpace_lt Complex.reLm.isLinear 1
  exact h1.inter h2

/-- Every point of `critStrip` is distinct from the pole $s = 1$. -/
theorem ne_one_of_mem_critStrip {s : ℂ} (hs : s ∈ critStrip) : s ≠ 1 := by
  intro h
  rw [h] at hs
  norm_num [mem_critStrip] at hs

/-- Vertical shifts keep `critStrip` invariant. -/
theorem add_mul_I_mem_critStrip {s : ℂ} (τ : ℝ) :
    s + (τ : ℂ) * I ∈ critStrip ↔ s ∈ critStrip := by
  simp [mem_critStrip]

/-- Every vertical shift of a point in `critStrip` avoids $s = 1$. -/
theorem shift_ne_one_of_mem_critStrip {s : ℂ} (hs : s ∈ critStrip) (τ : ℝ) :
    s + (τ : ℂ) * I ≠ 1 :=
  ne_one_of_mem_critStrip ((add_mul_I_mem_critStrip τ).mpr hs)

/-- For $r \ge 0$, the closed disc $\overline{B}(s_0, r)$ lies in `critStrip` if and
only if $\frac{1}{2} < \mathrm{Re}(s_0) - r$ and $\mathrm{Re}(s_0) + r < 1$. -/
theorem closedBall_subset_critStrip_iff {s₀ : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    closedBall s₀ r ⊆ critStrip ↔ 1 / 2 < s₀.re - r ∧ s₀.re + r < 1 := by
  constructor
  · intro hD
    have hleft : s₀ - (r : ℂ) ∈ closedBall s₀ r := by
      rw [mem_closedBall, dist_eq_norm]
      have hsub : s₀ - (r : ℂ) - s₀ = -(r : ℂ) := by ring
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr]
    have hright : s₀ + (r : ℂ) ∈ closedBall s₀ r := by
      rw [mem_closedBall, dist_eq_norm]
      have hsub : s₀ + (r : ℂ) - s₀ = (r : ℂ) := by ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg hr]
    exact ⟨by simpa using (mem_critStrip.mp (hD hleft)).1,
      by simpa using (mem_critStrip.mp (hD hright)).2⟩
  · rintro ⟨hlo, hhi⟩ s hs
    rw [mem_closedBall, dist_eq_norm] at hs
    have hre : |s.re - s₀.re| ≤ r := by
      calc |s.re - s₀.re| = |(s - s₀).re| := by rw [sub_re]
        _ ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
        _ ≤ r := hs
    rw [abs_le] at hre
    exact mem_critStrip.mpr ⟨by linarith, by linarith⟩

/-- If $r \ge 0$ and $\overline{B}(s_0, r) \subseteq \mathcal{U}$, then $s_0 \in \mathcal{U}$. -/
theorem center_mem_critStrip_of_closedBall_subset {s₀ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hD : closedBall s₀ r ⊆ critStrip) : s₀ ∈ critStrip :=
  hD (mem_closedBall_self hr)

/-- If $r \ge 0$ and $\overline{B}(s_0, r) \subseteq \mathcal{U}$, then the exponent denominator
$2(\mathrm{Re}(s_0) - r) - 1$ is strictly positive. -/
theorem two_mul_sub_one_pos_of_closedBall_subset_critStrip {s₀ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hD : closedBall s₀ r ⊆ critStrip) : 0 < 2 * (s₀.re - r) - 1 := by
  have h := (closedBall_subset_critStrip_iff hr).mp hD
  linarith

/-- Every closed disc $\overline{B}(s_0, r) \subseteq \mathcal{U}$ with $r \ge 0$ satisfies
$r < \frac{1}{4}$. -/
theorem radius_lt_quarter_of_closedBall_subset_critStrip {s₀ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hD : closedBall s₀ r ⊆ critStrip) : r < 1 / 4 := by
  have h := (closedBall_subset_critStrip_iff hr).mp hD
  linarith

/-- Canonical enlarged concentric radius $R > r$ keeping
$\overline{B}(s_0, R) \subseteq \mathcal{U}$ for every closed disc
$\overline{B}(s_0, r) \subseteq \mathcal{U}$ with $r \ge 0$. -/
noncomputable def enlargedDiscRadius (s₀ : ℂ) (r : ℝ) : ℝ :=
  r + min (s₀.re - r - 1 / 2) (1 - (s₀.re + r)) / 2

/-- Definitional expansion of `enlargedDiscRadius`. -/
theorem enlargedDiscRadius_def (s₀ : ℂ) (r : ℝ) :
    enlargedDiscRadius s₀ r = r + min (s₀.re - r - 1 / 2) (1 - (s₀.re + r)) / 2 := by
  rfl

/-- For $r \ge 0$ and $\overline{B}(s_0, r) \subseteq \mathcal{U}$,
`r < enlargedDiscRadius s₀ r`. -/
theorem lt_enlargedDiscRadius {s₀ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hD : closedBall s₀ r ⊆ critStrip) : r < enlargedDiscRadius s₀ r := by
  obtain ⟨hlo, hhi⟩ := (closedBall_subset_critStrip_iff hr).mp hD
  rw [enlargedDiscRadius_def]
  have hmin : 0 < min (s₀.re - r - 1 / 2) (1 - (s₀.re + r)) := lt_min (by linarith) (by linarith)
  linarith

/-- For $r \ge 0$ and $\overline{B}(s_0, r) \subseteq \mathcal{U}$,
`0 < enlargedDiscRadius s₀ r`. -/
theorem enlargedDiscRadius_pos {s₀ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hD : closedBall s₀ r ⊆ critStrip) : 0 < enlargedDiscRadius s₀ r :=
  hr.trans_lt (lt_enlargedDiscRadius hr hD)

/-- For $r \ge 0$ and $\overline{B}(s_0, r) \subseteq \mathcal{U}$, the enlarged closed disc
$\overline{B}(s_0, R)$ with $R = \mathrm{enlargedDiscRadius}(s_0, r)$ still lies inside
`critStrip`. -/
theorem closedBall_enlargedDiscRadius_subset_critStrip {s₀ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hD : closedBall s₀ r ⊆ critStrip) :
    closedBall s₀ (enlargedDiscRadius s₀ r) ⊆ critStrip := by
  have hRpos := (enlargedDiscRadius_pos hr hD).le
  obtain ⟨hlo, hhi⟩ := (closedBall_subset_critStrip_iff hr).mp hD
  rw [closedBall_subset_critStrip_iff hRpos, enlargedDiscRadius_def]
  have hm1 : min (s₀.re - r - 1 / 2) (1 - (s₀.re + r)) ≤ s₀.re - r - 1 / 2 := min_le_left _ _
  have hm2 : min (s₀.re - r - 1 / 2) (1 - (s₀.re + r)) ≤ 1 - (s₀.re + r) := min_le_right _ _
  constructor <;> linarith

/-- The complement of any closed ball $\overline{B}(s_0, r)$ in $\mathbb{C}$ is connected. -/
theorem isConnected_compl_closedBall (s₀ : ℂ) (r : ℝ) :
    IsConnected (closedBall s₀ r)ᶜ := by
  rcases lt_or_ge r 0 with hr_neg | hr
  · rw [closedBall_eq_empty.mpr hr_neg, compl_empty]
    exact isConnected_univ
  refine IsPathConnected.isConnected ⟨s₀ + ((r + 1 : ℝ) : ℂ), ?_, ?_⟩
  · rw [mem_compl_iff, mem_closedBall, dist_eq_norm]
    have hsub : s₀ + ((r + 1 : ℝ) : ℂ) - s₀ = ((r + 1 : ℝ) : ℂ) := by ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  · intro z hz
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hz
    set R : ℝ := ‖z - s₀‖ + r + 1
    have hR_gt_r : r < R := by dsimp only [R]; linarith [norm_nonneg (z - s₀)]
    have hR_pos : 0 < R := hr.trans_lt hR_gt_r
    have hzR : ‖z - s₀‖ ≤ R := by dsimp only [R]; linarith
    have hzne : ‖z - s₀‖ ≠ 0 := (hr.trans_lt hz).ne'
    set w : ℂ := s₀ + ((R / ‖z - s₀‖ : ℝ) : ℂ) * (z - s₀)
    -- Outward radial segment from `z` to `w` on `sphere s₀ R`.
    let γ₁ : Path z w :=
      { toFun := fun t : unitInterval ↦
          s₀ + (((1 - (t : ℝ)) + (t : ℝ) * (R / ‖z - s₀‖) : ℝ) : ℂ) * (z - s₀)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp [w] }
    have hγ₁ : ∀ t : unitInterval, γ₁ t ∈ (closedBall s₀ r)ᶜ := fun t ↦ by
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
      have hsub : γ₁ t - s₀ =
          (((1 - (t : ℝ)) + (t : ℝ) * (R / ‖z - s₀‖) : ℝ) : ℂ) * (z - s₀) := by simp [γ₁]
      have hrat : 1 ≤ R / ‖z - s₀‖ := (one_le_div (hr.trans_lt hz)).mpr hzR
      have hscale_ge : 1 ≤ (1 - (t : ℝ)) + (t : ℝ) * (R / ‖z - s₀‖) := by
        nlinarith [t.2.1, t.2.2]
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc r < 1 * ‖z - s₀‖ := by simpa using hz
        _ ≤ ((1 - (t : ℝ)) + (t : ℝ) * (R / ‖z - s₀‖)) * ‖z - s₀‖ :=
              mul_le_mul_of_nonneg_right hscale_ge (norm_nonneg _)
    -- Circular arc from `w` to `s₀ + R`.
    set θ : ℝ := Complex.arg (z - s₀)
    have hw_eq : w = s₀ + (R : ℂ) * Complex.exp ((θ : ℂ) * I) := by
      have hpolar := Complex.norm_mul_exp_arg_mul_I (z - s₀)
      have hunit : (z - s₀) / (‖z - s₀‖ : ℂ) = Complex.exp ((θ : ℂ) * I) := by
        rw [div_eq_iff (ofReal_ne_zero.mpr hzne), mul_comm]
        exact hpolar.symm
      dsimp only [w]
      congr 1
      rw [ofReal_div, div_mul_eq_mul_div, mul_div_assoc, hunit]
    let γ₂ : Path w (s₀ + (R : ℂ)) :=
      { toFun := fun t : unitInterval ↦
          s₀ + (R : ℂ) * Complex.exp ((((1 - (t : ℝ)) * θ : ℝ) : ℂ) * I)
        continuous_toFun := by fun_prop
        source' := by simp [hw_eq]
        target' := by simp }
    have hγ₂ : ∀ t : unitInterval, γ₂ t ∈ (closedBall s₀ r)ᶜ := fun t ↦ by
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
      have hsub : γ₂ t - s₀ =
          (R : ℂ) * Complex.exp ((((1 - (t : ℝ)) * θ : ℝ) : ℂ) * I) := by simp [γ₂]
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hR_gt_r
    -- Radial segment along positive real axis from `s₀ + R` back to `s₀ + (r + 1)`.
    let γ₃ : Path (s₀ + (R : ℂ)) (s₀ + ((r + 1 : ℝ) : ℂ)) :=
      { toFun := fun t : unitInterval ↦
          s₀ + (((1 - (t : ℝ)) * R + (t : ℝ) * (r + 1) : ℝ) : ℂ)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hγ₃ : ∀ t : unitInterval, γ₃ t ∈ (closedBall s₀ r)ᶜ := fun t ↦ by
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
      have hsub : γ₃ t - s₀ = (((1 - (t : ℝ)) * R + (t : ℝ) * (r + 1) : ℝ) : ℂ) := by simp [γ₃]
      have hge : r < (1 - (t : ℝ)) * R + (t : ℝ) * (r + 1) := by
        have hR_ge : r + 1 ≤ R := by dsimp only [R]; linarith [norm_nonneg (z - s₀)]
        nlinarith [t.2.1, t.2.2]
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact hge
    have hj1 : JoinedIn (closedBall s₀ r)ᶜ z w := ⟨γ₁, hγ₁⟩
    have hj2 : JoinedIn (closedBall s₀ r)ᶜ w (s₀ + (R : ℂ)) := ⟨γ₂, hγ₂⟩
    have hj3 : JoinedIn (closedBall s₀ r)ᶜ (s₀ + (R : ℂ)) (s₀ + ((r + 1 : ℝ) : ℂ)) := ⟨γ₃, hγ₃⟩
    exact JoinedIn.symm (JoinedIn.trans (JoinedIn.trans hj1 hj2) hj3)

/-! ### 2. Horizontal-Continuation Logarithm of the Riemann Zeta Function -/

/-- Canonical horizontal-continuation branch of $\log \zeta(s)$ obtained by integrating
$(\zeta'/\zeta)(u + i\,\mathrm{Im}(s))$ horizontally from $u = 2$ to $u = \mathrm{Re}(s)$,
anchored at the Euler-product logarithm `Complex.logRiemannZeta` on $\mathrm{Re}(s) = 2$. -/
noncomputable def riemannZetaLog (s : ℂ) : ℂ :=
  Complex.logRiemannZeta ((2 : ℂ) + (s.im : ℂ) * I) -
    ∫ u in s.re..2, logDeriv riemannZeta ((u : ℂ) + (s.im : ℂ) * I)

/-- Definitional expansion of `riemannZetaLog`. -/
theorem riemannZetaLog_def (s : ℂ) :
    riemannZetaLog s =
      Complex.logRiemannZeta ((2 : ℂ) + (s.im : ℂ) * I) -
        ∫ u in s.re..2, logDeriv riemannZeta ((u : ℂ) + (s.im : ℂ) * I) := by
  rfl

/-- On the open half-plane $\mathrm{Re}(s) > 1$, `riemannZetaLog` coincides with the
canonical Dirichlet-series / Euler-product logarithm `Complex.logRiemannZeta`. -/
theorem riemannZetaLog_eq_logRiemannZeta {s : ℂ} (hs : 1 < s.re) :
    riemannZetaLog s = Complex.logRiemannZeta s := by
  rw [riemannZetaLog_def]
  set t : ℝ := s.im
  have hu_gt1 : ∀ u ∈ Set.uIcc s.re 2, 1 < ((u : ℂ) + (t : ℂ) * I).re := by
    intro u hu
    rw [Set.mem_uIcc] at hu
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hint : IntervalIntegrable (fun u : ℝ ↦ logDeriv riemannZeta ((u : ℂ) + (t : ℂ) * I))
      volume s.re 2 := by
    refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
    set z : ℂ := (u : ℂ) + (t : ℂ) * I
    have hz1 : 1 < z.re := hu_gt1 u hu
    have hzne1 : z ≠ 1 := fun h ↦ by rw [h, one_re] at hz1; linarith
    have hζne : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re hz1.le
    have han : AnalyticAt ℂ riemannZeta z :=
      DifferentiableOn.analyticAt
        (fun w (hw : w ∈ ({1} : Set ℂ)ᶜ) ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt)
        (isOpen_compl_singleton.mem_nhds hzne1)
    have hcont_at : ContinuousAt (logDeriv riemannZeta) z := by
      rw [funext (logDeriv_apply riemannZeta)]
      exact han.deriv.continuousAt.div han.continuousAt hζne
    have hmap : ContinuousWithinAt (fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I) (Set.uIcc s.re 2) u :=
      (Complex.continuous_ofReal.add continuous_const).continuousWithinAt
    exact ContinuousAt.comp_continuousWithinAt (g := logDeriv riemannZeta) hcont_at hmap
  have hint_eq :
      (∫ u in s.re..2, logDeriv riemannZeta ((u : ℂ) + (t : ℂ) * I)) =
        Complex.logRiemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I) -
          Complex.logRiemannZeta ((s.re : ℂ) + (t : ℂ) * I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Complex.logRiemannZeta ((x : ℂ) + (t : ℂ) * I)) (fun u hu ↦ ?_) hint
    set z : ℂ := (u : ℂ) + (t : ℂ) * I
    have hz : z ∈ {w : ℂ | 1 < w.re} := hu_gt1 u hu
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hd_at : DifferentiableAt ℂ Complex.logRiemannZeta z :=
      (Complex.differentiableOn_logRiemannZeta z hz).differentiableAt (hopen.mem_nhds hz)
    have hlogd : deriv Complex.logRiemannZeta z = logDeriv riemannZeta z :=
      TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp hopen Complex.differentiableOn_logRiemannZeta
        (fun _ hw ↦ Complex.exp_logRiemannZeta hw) hz
    have hinner : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I) (1 : ℂ) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((t : ℂ) * I)
    simpa [Function.comp_def, z, hlogd] using HasDerivAt.scomp u hd_at.hasDerivAt hinner
  rw [hint_eq]
  have hs_eq : ((s.re : ℂ) + (t : ℂ) * I) = s := Complex.re_add_im s
  have h2_eq : (((2 : ℝ) : ℂ) + (t : ℂ) * I) = (2 : ℂ) + (t : ℂ) * I := by push_cast; rfl
  rw [hs_eq, h2_eq]
  ring

/-- On any open horizontal half-strip $U = \{z \in \mathbb{C} : \sigma_0 < \mathrm{Re}(z) \wedge
t_1 < \mathrm{Im}(z) < t_2\}$ with $\sigma_0 < 2$, $t_1 < t_2$, $1 \notin U$, and $\zeta(z) \ne 0$
whenever $\sigma_0 < \mathrm{Re}(z) \le 1$ and $t_1 < \mathrm{Im}(z) < t_2$,
`riemannZetaLog` is complex differentiable on $U$ and satisfies
$\exp(\mathrm{riemannZetaLog}(z)) = \zeta(z)$ for all $z \in U$. -/
theorem differentiableOn_and_exp_riemannZetaLog_of_zeroFree {σ₀ t₁ t₂ : ℝ}
    (hσ₀ : σ₀ < 2) (ht : t₁ < t₂)
    (h1 : (1 : ℂ) ∉ {z : ℂ | σ₀ < z.re ∧ t₁ < z.im ∧ z.im < t₂})
    (hzf : ∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 → t₁ < z.im → z.im < t₂ → riemannZeta z ≠ 0) :
    DifferentiableOn ℂ riemannZetaLog {z : ℂ | σ₀ < z.re ∧ t₁ < z.im ∧ z.im < t₂} ∧
      ∀ z ∈ {z : ℂ | σ₀ < z.re ∧ t₁ < z.im ∧ z.im < t₂},
        Complex.exp (riemannZetaLog z) = riemannZeta z := by
  set U : Set ℂ := {z : ℂ | σ₀ < z.re ∧ t₁ < z.im ∧ z.im < t₂}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  have hU_conv : Convex ℝ U :=
    (convex_halfSpace_gt Complex.reLm.isLinear σ₀).inter
      ((convex_halfSpace_gt Complex.imLm.isLinear t₁).inter
        (convex_halfSpace_lt Complex.imLm.isLinear t₂))
  set tm : ℝ := (t₁ + t₂) / 2
  set z₀ : ℂ := (2 : ℂ) + (tm : ℂ) * I
  have hz₀_U : z₀ ∈ U := by
    refine ⟨by simp [z₀, hσ₀], ?_, ?_⟩
    · simp only [z₀, tm, add_im, im_ofNat, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
        mul_zero, add_zero, zero_add]; linarith
    · simp only [z₀, tm, add_im, im_ofNat, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
        mul_zero, add_zero, zero_add]; linarith
  have hU_sc : IsSimplyConnected U := by
    have : ContractibleSpace U := hU_conv.contractibleSpace ⟨z₀, hz₀_U⟩
    exact SimplyConnectedSpace.ofContractible U
  have hζ_diff : DifferentiableOn ℂ riemannZeta U := fun z hz ↦
    (differentiableAt_riemannZeta fun hEq ↦ h1 (hEq ▸ hz)).differentiableWithinAt
  have hζ_nz : (0 : ℂ) ∉ riemannZeta '' U := by
    rintro ⟨z, ⟨hzre, hzim1, hzim2⟩, hz0⟩
    rcases le_or_gt z.re 1 with hle | hgt
    · exact hzf z hzre hle hzim1 hzim2 hz0
    · exact riemannZeta_ne_zero_of_one_le_re hgt.le hz0
  obtain ⟨L, hL_diff, hL_exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hU_sc hU_open hζ_diff hζ_nz
  have hz₀_gt1 : 1 < z₀.re := by simp [z₀]
  set c : ℂ := Complex.logRiemannZeta z₀ - L z₀
  let L₁ : ℂ → ℂ := fun z ↦ L z + c
  have hL₁_diff : DifferentiableOn ℂ L₁ U := hL_diff.add (differentiableOn_const c)
  have hexp_c : Complex.exp c = 1 := by
    rw [Complex.exp_sub, Complex.exp_logRiemannZeta hz₀_gt1]
    have hLz₀ : Complex.exp (L z₀) = riemannZeta z₀ := hL_exp hz₀_U
    rw [hLz₀]
    exact div_self (riemannZeta_ne_zero_of_one_le_re hz₀_gt1.le)
  have hL₁_exp : EqOn (Complex.exp ∘ L₁) riemannZeta U := fun z hz ↦ by
    simp only [Function.comp_apply, L₁, Complex.exp_add, hexp_c, mul_one]
    exact hL_exp hz
  have hL₁_z₀ : L₁ z₀ = Complex.logRiemannZeta z₀ := by simp [L₁, c]
  -- On the convex open right sub-strip `V = U ∩ {z | 1 < z.re}`, `L₁` agrees with `logRiemannZeta`.
  set V : Set ℂ := U ∩ {z : ℂ | 1 < z.re}
  have hV_open : IsOpen V := hU_open.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hV_conv : Convex ℝ V := hU_conv.inter (convex_halfSpace_gt Complex.reLm.isLinear 1)
  have hz₀_V : z₀ ∈ V := ⟨hz₀_U, hz₀_gt1⟩
  have hL₁_eq_V : EqOn L₁ Complex.logRiemannZeta V :=
    TauCeti.eqOn_of_eqOn_exp_comp hV_open hV_conv.isPreconnected (hL₁_diff.mono inter_subset_left)
      (Complex.differentiableOn_logRiemannZeta.mono inter_subset_right)
      (hL₁_exp.mono inter_subset_left) (fun _ hz ↦ Complex.exp_logRiemannZeta hz.2)
      hz₀_V hL₁_z₀
  -- Show `L₁ z = riemannZetaLog z` for all `z ∈ U` by integrating `deriv L₁` along `[z.re, 2]`.
  have hL₁_eq_U : EqOn L₁ riemannZetaLog U := by
    intro z hz
    rcases hz with ⟨hzre, hzim1, hzim2⟩
    have h2z_V : (2 : ℂ) + (z.im : ℂ) * I ∈ V :=
      ⟨⟨by simp [hσ₀], by simpa using hzim1, by simpa using hzim2⟩, by simp⟩
    have hL₁_2 : L₁ ((2 : ℂ) + (z.im : ℂ) * I) =
        Complex.logRiemannZeta ((2 : ℂ) + (z.im : ℂ) * I) := hL₁_eq_V h2z_V
    have hu_U : ∀ u ∈ Set.uIcc z.re 2, ((u : ℂ) + (z.im : ℂ) * I) ∈ U := by
      intro u hu
      rw [Set.mem_uIcc] at hu
      refine ⟨?_, by simpa using hzim1, by simpa using hzim2⟩
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      rcases hu with ⟨h1', _⟩ | ⟨h1', _⟩ <;> linarith
    have hint : IntervalIntegrable (fun u : ℝ ↦ logDeriv riemannZeta ((u : ℂ) + (z.im : ℂ) * I))
        volume z.re 2 := by
      refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
      set w : ℂ := (u : ℂ) + (z.im : ℂ) * I
      have hw : w ∈ U := hu_U u hu
      have hwne1 : w ≠ 1 := fun hEq ↦ h1 (hEq ▸ hw)
      have hζne : riemannZeta w ≠ 0 := by
        rw [← hL₁_exp hw]; exact Complex.exp_ne_zero _
      have han : AnalyticAt ℂ riemannZeta w :=
        DifferentiableOn.analyticAt
          (fun v (hv : v ∈ ({1} : Set ℂ)ᶜ) ↦
            (differentiableAt_riemannZeta hv).differentiableWithinAt)
          (isOpen_compl_singleton.mem_nhds hwne1)
      have hcont_at : ContinuousAt (logDeriv riemannZeta) w := by
        rw [funext (logDeriv_apply riemannZeta)]
        exact han.deriv.continuousAt.div han.continuousAt hζne
      have hmap : ContinuousWithinAt (fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * I) (Set.uIcc z.re 2) u :=
        (Complex.continuous_ofReal.add continuous_const).continuousWithinAt
      exact ContinuousAt.comp_continuousWithinAt (g := logDeriv riemannZeta) hcont_at hmap
    have hint_eq :
        (∫ u in z.re..2, logDeriv riemannZeta ((u : ℂ) + (z.im : ℂ) * I)) =
          L₁ (((2 : ℝ) : ℂ) + (z.im : ℂ) * I) - L₁ ((z.re : ℂ) + (z.im : ℂ) * I) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ L₁ ((x : ℂ) + (z.im : ℂ) * I)) (fun u hu ↦ ?_) hint
      set w : ℂ := (u : ℂ) + (z.im : ℂ) * I
      have hw : w ∈ U := hu_U u hu
      have hd_at : DifferentiableAt ℂ L₁ w := (hL₁_diff w hw).differentiableAt (hU_open.mem_nhds hw)
      have hlogd : deriv L₁ w = logDeriv riemannZeta w :=
        TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp hU_open hL₁_diff hL₁_exp hw
      have hinner : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * I) (1 : ℂ) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((z.im : ℂ) * I)
      simpa [Function.comp_def, w, hlogd] using HasDerivAt.scomp u hd_at.hasDerivAt hinner
    rw [riemannZetaLog_def, hint_eq]
    have hz_eq : (z.re : ℂ) + (z.im : ℂ) * I = z := Complex.re_add_im z
    have h2_eq : (((2 : ℝ) : ℂ) + (z.im : ℂ) * I) = (2 : ℂ) + (z.im : ℂ) * I := by push_cast; rfl
    rw [hz_eq, h2_eq, ← hL₁_2]
    ring
  refine ⟨hL₁_diff.congr fun z hz ↦ (hL₁_eq_U hz).symm, fun z hz ↦ ?_⟩
  rw [← hL₁_eq_U hz]
  exact hL₁_exp hz

/-- Complex differentiability projection of
`differentiableOn_and_exp_riemannZetaLog_of_zeroFree`. -/
theorem differentiableOn_riemannZetaLog_of_zeroFree {σ₀ t₁ t₂ : ℝ}
    (hσ₀ : σ₀ < 2) (ht : t₁ < t₂)
    (h1 : (1 : ℂ) ∉ {z : ℂ | σ₀ < z.re ∧ t₁ < z.im ∧ z.im < t₂})
    (hzf : ∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 → t₁ < z.im → z.im < t₂ → riemannZeta z ≠ 0) :
    DifferentiableOn ℂ riemannZetaLog {z : ℂ | σ₀ < z.re ∧ t₁ < z.im ∧ z.im < t₂} :=
  (differentiableOn_and_exp_riemannZetaLog_of_zeroFree hσ₀ ht h1 hzf).1

/-- Exponential identity projection of
`differentiableOn_and_exp_riemannZetaLog_of_zeroFree`. -/
theorem exp_riemannZetaLog_of_zeroFree {σ₀ t₁ t₂ : ℝ}
    (hσ₀ : σ₀ < 2) (ht : t₁ < t₂)
    (h1 : (1 : ℂ) ∉ {z : ℂ | σ₀ < z.re ∧ t₁ < z.im ∧ z.im < t₂})
    (hzf : ∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 → t₁ < z.im → z.im < t₂ → riemannZeta z ≠ 0)
    {z : ℂ} (hz : z ∈ {w : ℂ | σ₀ < w.re ∧ t₁ < w.im ∧ w.im < t₂}) :
    Complex.exp (riemannZetaLog z) = riemannZeta z :=
  (differentiableOn_and_exp_riemannZetaLog_of_zeroFree hσ₀ ht h1 hzf).2 z hz

/-! ### 3. Principal Logarithm and Power Series of Twisted Euler Prime Factors -/

/-- For every complex number $w$ with $\|w\| < 1$, both $1 - w$ and $(1 - w)^{-1}$ have strictly
positive real part, so Mathlib's principal logarithm satisfies
$\log((1 - w)^{-1}) = -\log(1 - w)$. -/
theorem clog_inv_one_sub_eq_neg_clog {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.log ((1 - w)⁻¹) = -Complex.log (1 - w) := by
  have hre : 0 < (1 - w).re := by
    have habs : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    rw [sub_re, one_re]
    linarith [abs_le.mp habs]
  have hslit : 1 - w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  exact Complex.log_inv (1 - w) (Complex.slitPlane_arg_ne_pi hslit)

/-- For every integer $p \ge 2$, real phase $\theta \in \mathbb{R}$, and $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > 0$, we have $\|e(-\theta) / p^s\| \le 2^{-\mathrm{Re}(s)} < 1$. -/
theorem norm_stdExp_div_natCast_cpow_lt_one {p : ℕ} (hp : 2 ≤ p) (θ : ℝ) {s : ℂ}
    (hs : 0 < s.re) :
    ‖CircleMethod.stdExp (-θ) / (p : ℂ) ^ s‖ < 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  rw [norm_div, CircleMethod.norm_stdExp, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, one_div]
  have hp_gt1 : (1 : ℝ) < (p : ℝ) ^ s.re := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
    exact Real.one_lt_rpow hp1 hs
  exact inv_lt_one_of_one_lt₀ hp_gt1

/-- Principal-branch identity $\log((1 - e(-\theta)/p^s)^{-1}) = -\log(1 - e(-\theta)/p^s)$ for
every $p \ge 2$, $\theta \in \mathbb{R}$, and $\mathrm{Re}(s) > 0$. -/
theorem clog_inv_one_sub_stdExp_div_cpow {p : ℕ} (hp : 2 ≤ p) (θ : ℝ) {s : ℂ}
    (hs : 0 < s.re) :
    Complex.log ((1 - CircleMethod.stdExp (-θ) / (p : ℂ) ^ s)⁻¹) =
      -Complex.log (1 - CircleMethod.stdExp (-θ) / (p : ℂ) ^ s) :=
  clog_inv_one_sub_eq_neg_clog (norm_stdExp_div_natCast_cpow_lt_one hp θ hs)

/-- Mercator power-series expansion
$-\log(1 - e(-\theta)/p^s) = \sum_{k=0}^\infty \frac{e(-(k+1)\theta)}{(k+1)\,p^{(k+1)s}}$ for
$p \ge 2$, $\theta \in \mathbb{R}$, and $\mathrm{Re}(s) > 0$. -/
theorem hasSum_prime_eulerLog {p : ℕ} (hp : 2 ≤ p) (θ : ℝ) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun k : ℕ ↦
        CircleMethod.stdExp (-(((k + 1 : ℕ) : ℝ) * θ)) /
          (((k + 1 : ℕ) : ℂ) * (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s)))
      (-Complex.log (1 - CircleMethod.stdExp (-θ) / (p : ℂ) ^ s)) := by
  set w : ℂ := CircleMethod.stdExp (-θ) / (p : ℂ) ^ s
  have hw : ‖w‖ < 1 := norm_stdExp_div_natCast_cpow_lt_one hp θ hs
  have hmerc := Complex.hasSum_taylorSeries_neg_log hw
  rw [← hasSum_nat_add_iff' 1] at hmerc
  simp only [Finset.sum_range_one, Nat.cast_zero, div_zero, sub_zero] at hmerc
  refine hmerc.congr_fun fun k ↦ ?_
  have hexp : (CircleMethod.stdExp (-θ)) ^ (k + 1) =
      CircleMethod.stdExp (-(((k + 1 : ℕ) : ℝ) * θ)) := by
    induction k with
    | zero => simp
    | succ m ih =>
      have hsplit : -(((m + 1 + 1 : ℕ) : ℝ) * θ) = -(((m + 1 : ℕ) : ℝ) * θ) + (-θ) := by
        push_cast; ring
      rw [pow_succ, ih, hsplit, CircleMethod.stdExp_add]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : ∀ m : ℕ, ((p : ℂ) ^ s) ^ (m + 1) = (p : ℂ) ^ (((m + 1 : ℕ) : ℂ) * s) := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ih, ← Complex.cpow_add _ _ hp_ne]
      congr 1
      push_cast
      ring
  dsimp only [w]
  rw [div_pow, hexp, hcpow k, div_div, mul_comm ((p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s))]

/-! ### 4. Compact Supremum and Short-Interval Density Guards -/

/-- Continuity of $s \mapsto \zeta(s + i\tau)$ on any subset $K \subseteq \mathcal{U}$. -/
theorem continuousOn_riemannZeta_shift {K : Set ℂ} (hK : K ⊆ critStrip) (τ : ℝ) :
    ContinuousOn (fun s ↦ riemannZeta (s + (τ : ℂ) * I)) K := by
  intro s hs
  have hne : s + (τ : ℂ) * I ≠ 1 := shift_ne_one_of_mem_critStrip (hK hs) τ
  have hmap : ContinuousWithinAt (fun z : ℂ ↦ z + (τ : ℂ) * I) K s :=
    (continuous_id.add continuous_const).continuousWithinAt
  exact ContinuousAt.comp_continuousWithinAt (g := riemannZeta)
    (differentiableAt_riemannZeta hne).continuousAt hmap

/-- On a nonempty compact set $K \subseteq \mathbb{C}$, for continuous $g_1, g_2 : \mathbb{C} \to
\mathbb{C}$ on $K$, the supremum `sSup ((fun s ↦ ‖g₁ s - g₂ s‖) '' K)` is strictly less than
$\varepsilon$ if and only if $\|g_1(s) - g_2(s)\| < \varepsilon$ for all $s \in K$. -/
theorem sSup_norm_sub_lt_iff_of_continuousOn {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    {g₁ g₂ : ℂ → ℂ} (hg₁ : ContinuousOn g₁ K) (hg₂ : ContinuousOn g₂ K) {ε : ℝ} :
    sSup ((fun s ↦ ‖g₁ s - g₂ s‖) '' K) < ε ↔ ∀ s ∈ K, ‖g₁ s - g₂ s‖ < ε := by
  have hcont : ContinuousOn (fun s ↦ ‖g₁ s - g₂ s‖) K := (hg₁.sub hg₂).norm
  exact IsCompact.sSup_lt_iff_of_continuous hK hKne hcont ε

/-- Non-strict supremum characterization on nonempty compact sets $K \subseteq \mathbb{C}$. -/
theorem sSup_norm_sub_le_iff_of_continuousOn {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    {g₁ g₂ : ℂ → ℂ} (hg₁ : ContinuousOn g₁ K) (hg₂ : ContinuousOn g₂ K) {C : ℝ} :
    sSup ((fun s ↦ ‖g₁ s - g₂ s‖) '' K) ≤ C ↔ ∀ s ∈ K, ‖g₁ s - g₂ s‖ ≤ C := by
  have hcont : ContinuousOn (fun s ↦ ‖g₁ s - g₂ s‖) K := (hg₁.sub hg₂).norm
  have hcomp : IsCompact ((fun s ↦ ‖g₁ s - g₂ s‖) '' K) := hK.image_of_continuousOn hcont
  rw [csSup_le_iff hcomp.bddAbove (hKne.image _)]
  simp

/-- For any predicate $P : \mathbb{R} \to \mathrm{Prop}$ and $H > 0$, the normalized short-interval
outer Lebesgue measure $H^{-1} \cdot \mu\{\tau \in [T, T + H] : P(\tau)\}$ lies in $[0, 1]$. -/
theorem shortIntervalDensity_mem_Icc (P : ℝ → Prop) (T : ℝ) {H : ℝ} (hH : 0 < H) :
    H⁻¹ * volume.real {τ ∈ Icc T (T + H) | P τ} ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (inv_nonneg.mpr hH.le) measureReal_nonneg, ?_⟩
  have hsub : {τ ∈ Icc T (T + H) | P τ} ⊆ Icc T (T + H) := fun _ h ↦ h.1
  have hfin : volume (Icc T (T + H)) ≠ ⊤ := measure_Icc_lt_top.ne
  have hmono : volume.real {τ ∈ Icc T (T + H) | P τ} ≤ volume.real (Icc T (T + H)) :=
    measureReal_mono hsub hfin
  have hlen : volume.real (Icc T (T + H)) = H := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [hlen] at hmono
  calc H⁻¹ * volume.real {τ ∈ Icc T (T + H) | P τ} ≤ H⁻¹ * H :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hH.le)
    _ = 1 := inv_mul_cancel₀ hH.ne'

/-- Eventual boundedness from above and below (guarding `Filter.liminf` and `Filter.limsup`) for
any normalized short-interval Lebesgue density when $H(T) > 0$ eventually as $T \to \infty$. -/
theorem isBoundedUnder_shortIntervalDensity (P : ℝ → ℝ → Prop) {H : ℝ → ℝ}
    (hH : ∀ᶠ T in atTop, 0 < H T) :
    IsBoundedUnder (· ≤ ·) atTop
        (fun T ↦ (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) | P T τ}) ∧
      IsBoundedUnder (· ≥ ·) atTop
        (fun T ↦ (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) | P T τ}) ∧
      IsCoboundedUnder (· ≤ ·) atTop
        (fun T ↦ (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) | P T τ}) ∧
      IsCoboundedUnder (· ≥ ·) atTop
        (fun T ↦ (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) | P T τ}) := by
  have hub : IsBoundedUnder (· ≤ ·) atTop
      (fun T ↦ (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) | P T τ}) :=
    ⟨1, eventually_map.mpr <| hH.mono fun T hHT ↦ (shortIntervalDensity_mem_Icc (P T) T hHT).2⟩
  have hlb : IsBoundedUnder (· ≥ ·) atTop
      (fun T ↦ (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) | P T τ}) :=
    ⟨0, eventually_map.mpr <| hH.mono fun T hHT ↦ (shortIntervalDensity_mem_Icc (P T) T hHT).1⟩
  exact ⟨hub, hlb, hlb.isCobounded_le, hub.isCobounded_ge⟩

/-! ### 5. Bergman Area Mean-Value Inequality on Closed Discs -/

/-- **Bergman $L^2$-to-center inequality**: if $h : \mathbb{C} \to \mathbb{C}$ is complex
differentiable on $B(z_0, \rho)$ and continuous on $\overline{B}(z_0, \rho)$ with $\rho > 0$, then
$\|h(z_0)\|^2 \le (\pi \rho^2)^{-1} \iint_{\overline{B}(z_0, \rho)} \|h(z)\|^2\,\mathrm{d}A(z)$. -/
theorem norm_sq_le_inv_pi_mul_sq_setIntegral_closedBall {h : ℂ → ℂ} {z₀ : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hh_diff : DifferentiableOn ℂ h (ball z₀ ρ))
    (hh_cont : ContinuousOn h (closedBall z₀ ρ)) :
    ‖h z₀‖ ^ 2 ≤ (Real.pi * ρ ^ 2)⁻¹ * ∫ z in closedBall z₀ ρ, ‖h z‖ ^ 2 := by
  -- Translate `z₀` to `0` so `setIntegral_ball_eq_integral_circleAverage` applies directly.
  let g : ℂ → ℂ := fun w ↦ h (z₀ + w)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) ρ) := by
    refine hh_diff.comp (differentiableOn_const z₀ |>.add differentiableOn_id) ?_
    intro w hw
    simpa [mem_ball, dist_eq_norm] using hw
  have hg_cont : ContinuousOn g (closedBall (0 : ℂ) ρ) := by
    refine hh_cont.comp (continuous_const.add continuous_id).continuousOn ?_
    intro w hw
    simpa [mem_closedBall, dist_eq_norm] using hw
  have hshift_cl : ∫ w in closedBall (0 : ℂ) ρ, ‖g w‖ ^ 2 = ∫ z in closedBall z₀ ρ, ‖h z‖ ^ 2 := by
    have hmp : MeasurePreserving (fun w : ℂ ↦ z₀ + w) volume volume :=
      measurePreserving_add_left volume z₀
    have hpre : (fun w : ℂ ↦ z₀ + w) ⁻¹' closedBall z₀ ρ = closedBall (0 : ℂ) ρ := by
      ext w; simp [mem_closedBall, dist_eq_norm]
    simpa [g, hpre] using (hmp.setIntegral_preimage_emb
      (MeasurableEquiv.addLeft z₀).measurableEmbedding
      (fun z ↦ ‖h z‖ ^ 2) (closedBall z₀ ρ))
  rw [← hshift_cl]
  have h_inner : ∀ r ∈ Ioo (0 : ℝ) ρ,
      ‖g 0‖ ^ 2 ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in closedBall (0 : ℂ) ρ, ‖g w‖ ^ 2 := by
    intro r ⟨hr0, hrρ⟩
    have hvol_real : volume.real (ball (0 : ℂ) r) = Real.pi * r ^ 2 := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hr0.le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
    let μr : Measure ℂ := (volume (ball (0 : ℂ) r))⁻¹ • volume.restrict (ball (0 : ℂ) r)
    have hμr_prob : IsProbabilityMeasure μr := ⟨by
      change ((volume (ball (0 : ℂ) r))⁻¹ • volume.restrict (ball (0 : ℂ) r)) univ = 1
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel (measure_ball_pos (volume : Measure ℂ) (0 : ℂ) hr0).ne'
        measure_ball_lt_top.ne⟩
    have hinv_ne : (volume (ball (0 : ℂ) r))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (measure_ball_pos (volume : Measure ℂ) (0 : ℂ) hr0).ne'
    have hsub_cl : closedBall (0 : ℂ) r ⊆ closedBall (0 : ℂ) ρ :=
      closedBall_subset_closedBall hrρ.le
    have hg_ball_int : IntegrableOn g (ball (0 : ℂ) r) volume :=
      ((hg_cont.mono hsub_cl).integrableOn_compact (isCompact_closedBall 0 r)).mono_set
        ball_subset_closedBall
    have hg_int : Integrable (fun w ↦ ‖g w‖) μr :=
      (((hg_cont.mono hsub_cl).norm.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
        ball_subset_closedBall).smul_measure hinv_ne
    have hg2_int : Integrable (fun w ↦ ‖g w‖ ^ (2 : ℝ)) μr :=
      ((((hg_cont.mono hsub_cl).norm.rpow_const fun _ _ ↦ Or.inr zero_le_two).integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall).smul_measure hinv_ne
    have hball_mvp : ∫ w in ball (0 : ℂ) r, g w = (Real.pi * r ^ 2) • g 0 := by
      rw [Complex.setIntegral_ball_eq_integral_circleAverage hg_ball_int]
      have havg : ∀ u ∈ Ioo (0 : ℝ) r,
          (2 * Real.pi * u) • Real.circleAverage g 0 u = (2 * Real.pi * u) • g 0 := fun u hu ↦ by
        have hdu : DiffContOnCl ℂ g (ball (0 : ℂ) |u|) := by
          rw [abs_of_pos hu.1]
          exact ⟨hg_diff.mono (ball_subset_ball (hu.2.trans hrρ).le),
            hg_cont.mono (closure_ball_subset_closedBall.trans
              (closedBall_subset_closedBall (hu.2.trans hrρ).le))⟩
        rw [hdu.circleAverage]
      rw [setIntegral_congr_fun measurableSet_Ioo havg,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr0.le, intervalIntegral.integral_smul_const,
        intervalIntegral.integral_const_mul, integral_id]
      congr 1; ring
    have hmvp : g 0 = ∫ w, g w ∂μr := by
      rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, hvol_real, hball_mvp,
        smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have hfact : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩
    have hjensen :=
      Complex.DiskBergmanSpace.rpow_integral_norm_le_integral_norm_rpow (p := 2) hg_int hg2_int
    have hsq_eq : ∀ w : ℂ, ‖g w‖ ^ (2 : ℝ) = ‖g w‖ ^ 2 := fun _ ↦ Real.rpow_two _
    simp_rw [hsq_eq] at hjensen
    have hcl_int : IntegrableOn (fun w ↦ ‖g w‖ ^ 2) (closedBall (0 : ℂ) ρ) volume :=
      (hg_cont.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 ρ)
    calc ‖g 0‖ ^ 2 ≤ (∫ w, ‖g w‖ ∂μr) ^ (2 : ℝ) := by
            rw [Real.rpow_two]
            have hle : ‖g 0‖ ≤ ∫ w, ‖g w‖ ∂μr := hmvp ▸ norm_integral_le_integral_norm _
            exact pow_le_pow_left₀ (norm_nonneg (g 0)) hle 2
      _ ≤ ∫ w, ‖g w‖ ^ 2 ∂μr := hjensen
      _ = (Real.pi * r ^ 2)⁻¹ * ∫ w in ball (0 : ℂ) r, ‖g w‖ ^ 2 := by
            rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, hvol_real, smul_eq_mul]
      _ ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in closedBall (0 : ℂ) ρ, ‖g w‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact setIntegral_mono_set hcl_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall (ball_subset_closedBall.trans hsub_cl))
  have htend : Tendsto (fun r : ℝ ↦ (Real.pi * r ^ 2)⁻¹ * ∫ w in closedBall (0 : ℂ) ρ, ‖g w‖ ^ 2)
      (𝓝[<] ρ) (𝓝 ((Real.pi * ρ ^ 2)⁻¹ * ∫ w in closedBall (0 : ℂ) ρ, ‖g w‖ ^ 2)) := by
    have hpos : Real.pi * ρ ^ 2 ≠ 0 := ne_of_gt (mul_pos Real.pi_pos (pow_pos hρ 2))
    have hcont : ContinuousAt (fun r : ℝ ↦ (Real.pi * r ^ 2)⁻¹) ρ :=
      (continuousAt_const.mul (continuousAt_id.pow 2)).inv₀ hpos
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).mul_const _
  have hg0 : g 0 = h z₀ := by simp [g]
  rw [← hg0]
  exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hρ) h_inner)

/-- **Sub-disc $L^2$-to-uniform inequality**: for $0 \le r < R$, any $h : \mathbb{C} \to \mathbb{C}$
differentiable on $B(s_0, R)$ and continuous on $\overline{B}(s_0, R)$, and every
$s \in \overline{B}(s_0, r)$,
$\pi (R - r)^2 \|h(s)\|^2 \le \iint_{\overline{B}(s_0, R)} \|h(z)\|^2\,\mathrm{d}A(z)$. -/
theorem pi_mul_sub_sq_mul_norm_sq_le_setIntegral_closedBall {h : ℂ → ℂ} {s₀ : ℂ} {r R : ℝ}
    (hrR : r < R) (hh_diff : DifferentiableOn ℂ h (ball s₀ R))
    (hh_cont : ContinuousOn h (closedBall s₀ R)) {s : ℂ} (hs : s ∈ closedBall s₀ r) :
    Real.pi * (R - r) ^ 2 * ‖h s‖ ^ 2 ≤ ∫ z in closedBall s₀ R, ‖h z‖ ^ 2 := by
  set ρ : ℝ := R - r
  have hρ : 0 < ρ := sub_pos.mpr hrR
  have hsub_ball : ball s ρ ⊆ ball s₀ R := by
    intro z hz
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hs
    calc dist z s₀ ≤ dist z s + dist s s₀ := dist_triangle z s s₀
      _ < ρ + r := add_lt_add_of_lt_of_le hz hs
      _ = R := sub_add_cancel R r
  have hsub_cl : closedBall s ρ ⊆ closedBall s₀ R := by
    intro z hz
    rw [mem_closedBall] at hz hs ⊢
    calc dist z s₀ ≤ dist z s + dist s s₀ := dist_triangle z s s₀
      _ ≤ ρ + r := add_le_add hz hs
      _ = R := sub_add_cancel R r
  have hcenter := norm_sq_le_inv_pi_mul_sq_setIntegral_closedBall hρ (hh_diff.mono hsub_ball)
    (hh_cont.mono hsub_cl)
  have hpos : 0 < Real.pi * ρ ^ 2 := by positivity
  have hint_R : IntegrableOn (fun z ↦ ‖h z‖ ^ 2) (closedBall s₀ R) volume :=
    (hh_cont.norm.pow 2).integrableOn_compact (isCompact_closedBall s₀ R)
  calc Real.pi * ρ ^ 2 * ‖h s‖ ^ 2
      ≤ Real.pi * ρ ^ 2 * ((Real.pi * ρ ^ 2)⁻¹ * ∫ z in closedBall s ρ, ‖h z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcenter hpos.le
    _ = ∫ z in closedBall s ρ, ‖h z‖ ^ 2 := mul_inv_cancel_left₀ hpos.ne' _
    _ ≤ ∫ z in closedBall s₀ R, ‖h z‖ ^ 2 :=
          setIntegral_mono_set hint_R (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall hsub_cl)

/-! ### 6. Jordan Measurability, Short-Interval Uniform Distribution mod $1$, and Phase Sets -/

/-- The unit cube $[0, 1]^n$ in `Fin n → ℝ`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1

/-- Definitional expansion of `unitCube`. -/
theorem unitCube_def (n : ℕ) : unitCube n = Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1 := by
  rfl

@[simp, grind =]
theorem mem_unitCube {n : ℕ} {x : Fin n → ℝ} :
    x ∈ unitCube n ↔ ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1 := by
  rw [unitCube_def]
  constructor
  · intro hx i
    exact hx i (Set.mem_univ i)
  · intro hx i _
    exact hx i

/-- Coordinatewise fractional part $\{\gamma(\tau)\}$ mapping `Fin n → ℝ` into
$[0, 1)^n \subseteq [0, 1]^n$. -/
noncomputable def fractVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Int.fract (x i)

/-- Definitional expansion of `fractVec`. -/
theorem fractVec_def {n : ℕ} (x : Fin n → ℝ) : fractVec x = fun i ↦ Int.fract (x i) := by
  rfl

@[simp, grind =]
theorem fractVec_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    fractVec x i = Int.fract (x i) := by
  rfl

/-- Every coordinatewise fractional-part vector lies in the unit cube $[0, 1]^n$. -/
theorem fractVec_mem_unitCube {n : ℕ} (x : Fin n → ℝ) : fractVec x ∈ unitCube n :=
  mem_unitCube.mpr fun i ↦ ⟨Int.fract_nonneg (x i), (Int.fract_lt_one (x i)).le⟩

/-- Congruence membership modulo $1$ in $\mathbb{R}^n$: `MemModOne x S` holds iff $x - k \in S$
for some integer vector $k \in \mathbb{Z}^n$. -/
def MemModOne {n : ℕ} (x : Fin n → ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ k : Fin n → ℤ, (fun i ↦ x i - (k i : ℝ)) ∈ S

/-- Definitional expansion of `MemModOne`. -/
theorem memModOne_def {n : ℕ} (x : Fin n → ℝ) (S : Set (Fin n → ℝ)) :
    MemModOne x S ↔ ∃ k : Fin n → ℤ, (fun i ↦ x i - (k i : ℝ)) ∈ S := by
  rfl

/-- A subset $S \subseteq \mathbb{R}^n$ is Jordan measurable when it is bounded and its topological
frontier has Lebesgue measure zero. -/
def IsJordanMeasurable {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  Bornology.IsBounded S ∧ volume (frontier S) = 0

/-- Definitional expansion of `IsJordanMeasurable`. -/
theorem isJordanMeasurable_def {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsJordanMeasurable S ↔ Bornology.IsBounded S ∧ volume (frontier S) = 0 := by
  rfl

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}^n$ is uniformly distributed modulo $1$ in short
intervals of length $H(T)$ if for every box $\Pi = \prod_{j=1}^n [a_j, b_j] \subseteq [0, 1]^n$ with
$0 \le a_j < b_j \le 1$, the normalized measure of $\{\tau \in [T, T + H(T)] : \gamma(\tau) \in \Pi
\pmod{1}\}$ converges to $\prod_{j=1}^n (b_j - a_j)$ as $T \to \infty$. -/
def IsUnifDistModOneShort {n : ℕ} (γ : ℝ → (Fin n → ℝ)) (H : ℝ → ℝ) : Prop :=
  ∀ a b : Fin n → ℝ, (∀ j : Fin n, 0 ≤ a j ∧ a j < b j ∧ b j ≤ 1) →
    Tendsto (fun T : ℝ ↦
      (H T)⁻¹ * volume.real
        {τ ∈ Icc T (T + H T) | MemModOne (γ τ) (Set.pi Set.univ fun j ↦ Icc (a j) (b j))})
      atTop (𝓝 (∏ j : Fin n, (b j - a j)))

/-- Definitional expansion of `IsUnifDistModOneShort`. -/
theorem isUnifDistModOneShort_def {n : ℕ} (γ : ℝ → (Fin n → ℝ)) (H : ℝ → ℝ) :
    IsUnifDistModOneShort γ H ↔
      ∀ a b : Fin n → ℝ, (∀ j : Fin n, 0 ≤ a j ∧ a j < b j ∧ b j ≤ 1) →
        Tendsto (fun T : ℝ ↦
          (H T)⁻¹ * volume.real
            {τ ∈ Icc T (T + H T) | MemModOne (γ τ) (Set.pi Set.univ fun j ↦ Icc (a j) (b j))})
          atTop (𝓝 (∏ j : Fin n, (b j - a j))) := by
  rfl

/-- Evaluation of a continuous function $F \in C(D, \mathbb{C})$ on $\mathbb{R}^n$, taking $F(x)$
for $x \in D$ and $0$ off $D$ (guarding evaluation at $\{\gamma(\tau)\}$ along boundary integer
hits). -/
noncomputable def evalOnSubtype {n : ℕ} {D : Set (Fin n → ℝ)} (F : C(D, ℂ))
    (x : Fin n → ℝ) : ℂ := by
  classical
  exact if hx : x ∈ D then F ⟨x, hx⟩ else 0

/-- Definitional expansion of `evalOnSubtype` on $D$. -/
@[simp, grind =]
theorem evalOnSubtype_of_mem {n : ℕ} {D : Set (Fin n → ℝ)} (F : C(D, ℂ))
    {x : Fin n → ℝ} (hx : x ∈ D) :
    evalOnSubtype F x = F ⟨x, hx⟩ := by
  simp [evalOnSubtype, hx]

/-- Definitional expansion of `evalOnSubtype` outside $D$. -/
@[simp, grind =]
theorem evalOnSubtype_of_notMem {n : ℕ} {D : Set (Fin n → ℝ)} (F : C(D, ℂ))
    {x : Fin n → ℝ} (hx : x ∉ D) :
    evalOnSubtype F x = 0 := by
  simp [evalOnSubtype, hx]

/-- The short-interval prime-phase alignment set
$C(\delta, M, T) = \{\tau \in [T, T + H] :
\|\theta_p - \frac{\tau \log p}{2\pi}\| < \frac{\delta}{2} \text{ for all } p \in M\}$. -/
def phaseAlignSet (δ : ℝ) (M : Finset ℕ) (θ : ℕ → ℝ) (T H : ℝ) : Set ℝ :=
  {τ ∈ Icc T (T + H) |
    ∀ p ∈ M, Real.distInt (θ p - τ * Real.log p / (2 * Real.pi)) < δ / 2}

/-- Definitional expansion of `phaseAlignSet`. -/
theorem phaseAlignSet_def (δ : ℝ) (M : Finset ℕ) (θ : ℕ → ℝ) (T H : ℝ) :
    phaseAlignSet δ M θ T H =
      {τ ∈ Icc T (T + H) |
        ∀ p ∈ M, Real.distInt (θ p - τ * Real.log p / (2 * Real.pi)) < δ / 2} := by
  rfl

@[simp, grind =]
theorem mem_phaseAlignSet {δ : ℝ} {M : Finset ℕ} {θ : ℕ → ℝ} {T H τ : ℝ} :
    τ ∈ phaseAlignSet δ M θ T H ↔
      τ ∈ Icc T (T + H) ∧
        ∀ p ∈ M, Real.distInt (θ p - τ * Real.log p / (2 * Real.pi)) < δ / 2 := by
  rfl

/-- Finite-coordinate torus phase neighborhood
$C(\delta, S) = \{\vartheta \in [0, 1]^n : \|\theta_i - \vartheta_i\| < \frac{\delta}{2}
\text{ for all } i \in S\}$. -/
def phaseTorusSet {n : ℕ} (δ : ℝ) (S : Set (Fin n)) (θ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {ϑ ∈ unitCube n | ∀ i ∈ S, Real.distInt (θ i - ϑ i) < δ / 2}

/-- Definitional expansion of `phaseTorusSet`. -/
theorem phaseTorusSet_def {n : ℕ} (δ : ℝ) (S : Set (Fin n)) (θ : Fin n → ℝ) :
    phaseTorusSet δ S θ =
      {ϑ ∈ unitCube n | ∀ i ∈ S, Real.distInt (θ i - ϑ i) < δ / 2} := by
  rfl

@[simp, grind =]
theorem mem_phaseTorusSet {n : ℕ} {δ : ℝ} {S : Set (Fin n)} {θ ϑ : Fin n → ℝ} :
    ϑ ∈ phaseTorusSet δ S θ ↔
      ϑ ∈ unitCube n ∧ ∀ i ∈ S, Real.distInt (θ i - ϑ i) < δ / 2 := by
  rfl

end Papers.arxiv_2502_15364
