module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai A. Shirokov, Andrei V. Vasin, "On
   harmonic approximation of Lipschitz functions on compacts in $\mathbb{R}^d$",
   arXiv:2508.02798, https://arxiv.org/abs/2508.02798v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.WhitneySmoothExtension
public import Papers.arxiv_2508_02798.Definitions
public import TauCeti.Analysis.InnerProductSpace.Harmonic.InteriorLp

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball

/-!
# Section 2 Preliminaries: Whitney Extension, Mollification, Gradient & Covering Bounds

This module formalizes Section 2 of Shirokov and Vasin (`arXiv:2508.02798`):
- **Section 2.1–2.2**: the anchored Whitney extension structure (`IsSteinWhitneyExtension`)
  together with its inhabitant and uniform-constant existence theorem
  (`exists_isSteinWhitneyExtension`), normalized bump mollification (`standardBump`, `mollifyReg`)
  with $C^\infty$ regularity (`contDiff_mollifyReg`), uniform approximation
  (`norm_mollifyReg_sub_le`), seminorm contraction (`modulusLipSeminorm_mollifyReg_le`),
  scale-uniform iterated derivative bounds on $\mathbb{R}^d \setminus K$
  (`norm_iteratedFDeriv_mollifyReg_le`, `exists_mollifyReg_iteratedFDeriv_le`), and unconditional
  $C^\infty_c$ anchored regularization (`exists_smooth_compact_approx`).
- **Section 2.3**: the interior gradient estimate for harmonic functions on Euclidean balls
  (`exists_norm_fderiv_harmonicOnNhd_ball_le`) and on $\delta$-neighborhoods under $2\delta$-scale
  approximation (`exists_norm_fderiv_le_of_harmonic_approx_two_mul`).
- **Section 2.4**: the subcritical dyadic covering bound for volume-porous sets
  (`porous_dyadic_covering_lemma`, Lemma `\ref{l_cov}`, `AP_RD.tex:313-320`).

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Convolution NNReal

namespace Papers.arxiv_2508_02798

/-! ### Section 2.1–2.2: Whitney Extension and Smooth Mollification -/

/-- Properties (1)--(4) of the anchored Whitney extension $\widetilde{f}$ of $f - f(x_0)$
($f \in \mathrm{Lip}_\omega(K)$, $x_0 \in K$) to $\mathbb{R}^d$ compactly supported inside the
interior of a coordinate cube $R_0 = \mathrm{axisCube}(a_0, \ell_0)$ with $\ell_0 > 1$. -/
structure IsSteinWhitneyExtension {d : ℕ} (ω : ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (f f_ext : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ a₀ : EuclideanSpace ℝ (Fin d)) (ℓ₀ : ℝ) : Prop where
  one_lt_side : 1 < ℓ₀
  x₀_mem : x₀ ∈ K
  subset_cube : K ⊆ interior (Metric.axisCube a₀ ℓ₀)
  eqOn_K : ∀ x ∈ K, f_ext x = f x - f x₀
  hasCompactSupport : HasCompactSupport f_ext
  tsupport_subset : tsupport f_ext ⊆ interior (Metric.axisCube a₀ ℓ₀)
  contDiffOn_compl : ContDiffOn ℝ (⊤ : ℕ∞) f_ext Kᶜ
  isModulusLipschitz : Metric.IsModulusLipschitz ω f_ext
  seminorm_le : ∃ C > 0, Metric.modulusLipSeminorm ω f_ext ≤ C * lipOmegaSeminormOn ω f K
  iteratedFDeriv_le : ∀ k : ℕ, 1 ≤ k → ∃ C_k > 0, ∀ x ∉ K,
    ‖iteratedFDeriv ℝ k f_ext x‖ ≤
      C_k * lipOmegaSeminormOn ω f K * (ω (Metric.infDist x K) / Metric.infDist x K ^ k)

/-- Existence and non-vacuity of `IsSteinWhitneyExtension` (`AP_RD.tex:186-197`, anchored by
subtracting $f(x_0)$ to repair Section 2.1's constant-function compact-support obstruction):
given compact $K \subseteq \mathrm{int}(R_0)$ with $\ell_0 > 1$, there exist constants $C > 0$
and $C_k > 0$ ($k \in \mathbb{N}$) depending only on $(d, K, a_0, \ell_0)$ such that every modulus
$\omega$, $f \in \mathrm{Lip}_\omega(K)$, and $x_0 \in K$ admit an anchored Whitney extension
`f_ext` satisfying `IsSteinWhitneyExtension ω K f f_ext x₀ a₀ ℓ₀` with those uniform
constants. -/
theorem exists_isSteinWhitneyExtension {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {a₀ : EuclideanSpace ℝ (Fin d)} {ℓ₀ : ℝ} (hℓ₀ : 1 < ℓ₀)
    (hKR₀ : K ⊆ interior (Metric.axisCube a₀ ℓ₀)) :
    ∃ C : ℝ, 0 < C ∧ ∃ C_deriv : ℕ → ℝ, (∀ k : ℕ, 0 < C_deriv k) ∧
      ∀ (ω : ℝ → ℝ), IsContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), IsLipOmegaOn ω f K →
      ∀ x₀ ∈ K, ∃ f_ext : EuclideanSpace ℝ (Fin d) → ℝ,
        IsSteinWhitneyExtension ω K f f_ext x₀ a₀ ℓ₀ ∧
        Metric.modulusLipSeminorm ω f_ext ≤ C * lipOmegaSeminormOn ω f K ∧
        (∀ k : ℕ, 1 ≤ k → ∀ x ∉ K,
          ‖iteratedFDeriv ℝ k f_ext x‖ ≤
            C_deriv k * lipOmegaSeminormOn ω f K *
              (ω (Metric.infDist x K) / Metric.infDist x K ^ k)) := by
  obtain ⟨C, hC, C_deriv, hCderiv, hext⟩ :=
    Metric.exists_hasCompactSupport_contDiffOn_compl_extension_sub hK isOpen_interior
      ((Metric.isBounded_axisCube a₀ ℓ₀).subset interior_subset) hKR₀
  refine ⟨C, hC, C_deriv, hCderiv, fun ω hω f hf x₀ hx₀ ↦ ?_⟩
  obtain ⟨f_ext, hf_eq, hf_cpt, hf_tsupp, hf_cd, hf_lip, hf_sem, hf_deriv⟩ :=
    hext ω hω f hf x₀ hx₀
  refine ⟨f_ext, {
    one_lt_side := hℓ₀
    x₀_mem := hx₀
    subset_cube := hKR₀
    eqOn_K := hf_eq
    hasCompactSupport := hf_cpt
    tsupport_subset := hf_tsupp
    contDiffOn_compl := hf_cd
    isModulusLipschitz := hf_lip
    seminorm_le := ⟨C, hC, hf_sem⟩
    iteratedFDeriv_le := fun k hk ↦ ⟨C_deriv k, hCderiv k, hf_deriv k hk⟩
  }, hf_sem, hf_deriv⟩

/-- Standard radial smooth bump function at the origin with inner radius $\varepsilon / 2$ and
outer radius $\varepsilon$ for $\varepsilon > 0$. -/
@[expose] noncomputable def standardBump {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε

/-- Normalized bump mollification $g_\varepsilon = \rho_\varepsilon \ast g$ in $\mathbb{R}^d$. -/
@[expose] noncomputable def mollifyReg {d : ℕ} (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  ρ.normed MeasureTheory.volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] g

/-- Definitional expansion of `mollifyReg`. -/
theorem mollifyReg_def {d : ℕ} (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    mollifyReg ρ g =
      ρ.normed MeasureTheory.volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] g :=
  rfl

/-- Pointwise evaluation formula for `mollifyReg`. -/
@[simp]
theorem mollifyReg_apply {d : ℕ} (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mollifyReg ρ g x =
      (ρ.normed MeasureTheory.volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] g) x :=
  rfl

/-- Mollification with a normalized smooth bump yields a $C^\infty$ function on $\mathbb{R}^d$. -/
theorem contDiff_mollifyReg {d : ℕ} (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MeasureTheory.LocallyIntegrable g MeasureTheory.volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyReg ρ g) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ρ.contDiff_normed hg

/-- Mollification preserves compact support. -/
theorem hasCompactSupport_mollifyReg {d : ℕ} (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (mollifyReg ρ g) :=
  ρ.hasCompactSupport_normed_convolution hg

/-- The topological support of `mollifyReg ρ g` lies in the closed `ρ.rOut`-thickening of
`tsupport g`. -/
theorem tsupport_mollifyReg_subset_cthickening {d : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (mollifyReg ρ g) ⊆ Metric.cthickening ρ.rOut (tsupport g) :=
  ρ.tsupport_normed_convolution_subset_cthickening g

/-- Uniform approximation bound
$|(\rho \ast g)(x) - g(x)| \le \|g\|_\omega\,\omega(r_{\mathrm{out}})$
for globally $\omega$-Lipschitz functions. -/
theorem norm_mollifyReg_sub_le {d : ℕ} {ω : ℝ → ℝ} (hω : IsContinuityModulus ω)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Metric.IsModulusLipschitz ω g)
    (x : EuclideanSpace ℝ (Fin d)) :
    |mollifyReg ρ g x - g x| ≤ Metric.modulusLipSeminorm ω g * ω ρ.rOut := by
  simpa only [mollifyReg_apply, Real.dist_eq] using
    ρ.dist_normed_convolution_le_of_isModulusLipschitz hω hg x

/-- Mollification preserves global $\omega$-Lipschitz regularity without increasing the
$\omega$-Lipschitz seminorm. -/
theorem modulusLipSeminorm_mollifyReg_le {d : ℕ} {ω : ℝ → ℝ} (hω : IsContinuityModulus ω)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Metric.IsModulusLipschitz ω g) :
    Metric.IsModulusLipschitz ω (mollifyReg ρ g) ∧
      Metric.modulusLipSeminorm ω (mollifyReg ρ g) ≤ Metric.modulusLipSeminorm ω g :=
  ⟨ρ.isModulusLipschitz_normed_convolution hω hg,
    ρ.modulusLipSeminorm_normed_convolution_le hω hg⟩

section IteratedFDerivMollify

private lemma standardBump_apply_eq {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (t : EuclideanSpace ℝ (Fin d)) :
    (standardBump hε : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) t =
      (standardBump (zero_lt_one : (0 : ℝ) < 1) :
        ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (ε⁻¹ • t) := by
  have hratio : ε / (ε / 2) = (1 : ℝ) / ((1 : ℝ) / 2) := by field_simp
  have hscale : (ε / 2)⁻¹ • t = ((1 : ℝ) / 2)⁻¹ • (ε⁻¹ • t) := by
    rw [smul_smul]
    congr 1
    field_simp
  simp only [ContDiffBump.apply, sub_zero, standardBump]
  rw [hratio, hscale]

private lemma standardBump_normed_apply_eq {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (t : EuclideanSpace ℝ (Fin d)) :
    (standardBump (d := d) hε).normed MeasureTheory.volume t =
      (ε⁻¹ ^ d) * (standardBump (d := d) (zero_lt_one : (0 : ℝ) < 1)).normed
        MeasureTheory.volume (ε⁻¹ • t) := by
  let ρ₁ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := standardBump zero_lt_one
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hI : ∫ s : EuclideanSpace ℝ (Fin d),
      (standardBump (d := d) hε : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) s
        ∂MeasureTheory.volume =
      ((ε⁻¹) ^ d)⁻¹ * ∫ s : EuclideanSpace ℝ (Fin d), (ρ₁ : ContDiffBump _) s
        ∂MeasureTheory.volume := by
    simp_rw [standardBump_apply_eq hε]
    rw [MeasureTheory.Measure.integral_comp_smul_of_nonneg MeasureTheory.volume
      (fun s ↦ (ρ₁ : ContDiffBump _) s) ε⁻¹ (hR := inv_nonneg.mpr hε.le), hfin, smul_eq_mul]
  have hI0 : ∫ s : EuclideanSpace ℝ (Fin d), (ρ₁ : ContDiffBump _) s
      ∂MeasureTheory.volume ≠ 0 :=
    (ρ₁.integral_pos).ne'
  have hεd : (ε⁻¹) ^ d ≠ 0 := pow_ne_zero d (inv_ne_zero hε.ne')
  dsimp only [ρ₁] at hI hI0
  simp only [ContDiffBump.normed_def]
  rw [hI, standardBump_apply_eq hε]
  field_simp

private noncomputable def bumpDerivIntegral (d k : ℕ) : ℝ :=
  ∫ s : EuclideanSpace ℝ (Fin d),
    ‖iteratedFDeriv ℝ k
      ((standardBump (d := d) (zero_lt_one : (0 : ℝ) < 1)).normed MeasureTheory.volume) s‖
      ∂MeasureTheory.volume

private lemma bumpDerivIntegral_nonneg (d k : ℕ) : 0 ≤ bumpDerivIntegral d k :=
  MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _

private lemma integral_norm_iteratedFDeriv_standardBump {d : ℕ} (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ t : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ k ((standardBump (d := d) hε).normed MeasureTheory.volume) t‖
        ∂MeasureTheory.volume =
      bumpDerivIntegral d k * (ε⁻¹ ^ k) := by
  let ρ₁ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := standardBump zero_lt_one
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ρ₁.normed MeasureTheory.volume (ε⁻¹ • z)
  have hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁ :=
    ρ₁.contDiff_normed.comp (contDiff_id.const_smul ε⁻¹)
  have hfun : (standardBump (d := d) hε).normed MeasureTheory.volume = (ε⁻¹ ^ d) • f₁ := by
    ext t
    simp only [Pi.smul_apply, f₁, smul_eq_mul]
    exact standardBump_normed_apply_eq hε t
  have hcomp : iteratedFDeriv ℝ k f₁ =
      fun z ↦ (ε⁻¹ ^ k) • iteratedFDeriv ℝ k (ρ₁.normed MeasureTheory.volume) (ε⁻¹ • z) :=
    iteratedFDeriv_comp_const_smul ε⁻¹ (ρ₁.contDiff_normed.of_le (by exact_mod_cast le_top))
  have hnorm : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ k ((standardBump (d := d) hε).normed MeasureTheory.volume) t‖ =
        (ε⁻¹ ^ d * ε⁻¹ ^ k) *
          ‖iteratedFDeriv ℝ k (ρ₁.normed MeasureTheory.volume) (ε⁻¹ • t)‖ := by
    intro t
    rw [hfun, iteratedFDeriv_const_smul_apply
      ((hf₁.of_le (by exact_mod_cast le_top)).contDiffAt), congrFun hcomp t]
    simp only [norm_smul, Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hε]
    ring
  simp_rw [hnorm, MeasureTheory.integral_const_mul]
  rw [MeasureTheory.Measure.integral_comp_smul_of_nonneg MeasureTheory.volume
    (fun s ↦ ‖iteratedFDeriv ℝ k (ρ₁.normed MeasureTheory.volume) s‖) ε⁻¹
    (hR := inv_nonneg.mpr hε.le), hfin, smul_eq_mul]
  have hεd : (ε⁻¹) ^ d ≠ 0 := pow_ne_zero d (inv_ne_zero hε.ne')
  dsimp only [ρ₁, bumpDerivIntegral]
  field_simp

private lemma norm_iteratedFDeriv_mollifyReg_small_radius {d : ℕ} {ω : ℝ → ℝ}
    (hω : IsContinuityModulus ω) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hK_ne : K.Nonempty)
    {f f_ext : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_anc a₀ : EuclideanSpace ℝ (Fin d)} {ℓ₀ : ℝ}
    (hext : IsSteinWhitneyExtension ω K f f_ext x_anc a₀ ℓ₀) (k : ℕ) {C_k : ℝ} (hCk : 0 < C_k)
    (hCk_bound : ∀ x ∉ K, ‖iteratedFDeriv ℝ k f_ext x‖ ≤
      C_k * lipOmegaSeminormOn ω f K * (ω (Metric.infDist x K) / Metric.infDist x K ^ k))
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ K) (hρ : ρ.rOut ≤ Metric.infDist x K / 2) :
    ‖iteratedFDeriv ℝ k (mollifyReg ρ f_ext) x‖ ≤
      (2 ^ (k + 1) * C_k) * lipOmegaSeminormOn ω f K *
        (ω (Metric.infDist x K) / Metric.infDist x K ^ k) := by
  set dK : ℝ := Metric.infDist x K
  have hdK : 0 < dK := (hK.isClosed.notMem_iff_infDist_pos hK_ne).mp hx
  have hε_pos : 0 < ρ.rOut := ρ.rOut_pos
  have hrIn_pos : 0 < (5 / 4 : ℝ) * ρ.rOut := by positivity
  have hrIn_lt : (5 / 4 : ℝ) * ρ.rOut < (3 / 2 : ℝ) * ρ.rOut := by linarith
  let χ : ContDiffBump x := ⟨(5 / 4) * ρ.rOut, (3 / 2) * ρ.rOut, hrIn_pos, hrIn_lt⟩
  let g_loc : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ χ z * f_ext z
  have hg_cpt : HasCompactSupport g_loc := χ.hasCompactSupport.mul_right
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g_loc := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : dist z x < dK
    · have hball_sub : Metric.ball x dK ⊆ Kᶜ := by
        intro w hw hwK
        rw [Metric.mem_ball, dist_comm] at hw
        exact not_le_of_gt hw (Metric.infDist_le_dist_of_mem hwK)
      have hf_on : ContDiffOn ℝ (⊤ : ℕ∞) f_ext (Metric.ball x dK) :=
        hext.contDiffOn_compl.mono hball_sub
      exact (χ.contDiff.contDiffAt).mul (hf_on.contDiffAt (Metric.isOpen_ball.mem_nhds hz))
    · push Not at hz
      have hdist_gt : (3 / 2 : ℝ) * ρ.rOut < dist z x := by linarith
      set rz : ℝ := dist z x - (3 / 2 : ℝ) * ρ.rOut
      have hrz : 0 < rz := sub_pos.mpr hdist_gt
      have hev : g_loc =ᶠ[𝓝 z] 0 := by
        filter_upwards [Metric.ball_mem_nhds z hrz] with w hw
        have hw_ge : χ.rOut ≤ dist w x := by
          have htri : dist z x ≤ dist z w + dist w x := dist_triangle z w x
          have hzw : dist w z < rz := Metric.mem_ball.mp hw
          rw [dist_comm] at hzw
          dsimp only [rz] at hzw
          change (3 / 2 : ℝ) * ρ.rOut ≤ dist w x
          linarith
        simp [g_loc, χ.zero_of_le_dist hw_ge]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have heq_nhd : mollifyReg ρ f_ext =ᶠ[𝓝 x] mollifyReg ρ g_loc := by
    filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < ρ.rOut / 4)] with z hz
    simp only [mollifyReg_apply, convolution_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ.rOut
    · have hzt : z - t ∈ Metric.closedBall x χ.rIn := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 : ‖z - x‖ < ρ.rOut / 4 := by
          simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        have h2 : ‖t‖ < ρ.rOut := by
          simpa [dist_eq_norm] using Metric.mem_ball.mp ht
        calc
          ‖z - t - x‖ = ‖(z - x) - t‖ := by congr 1; abel
          _ ≤ ‖z - x‖ + ‖t‖ := norm_sub_le _ _
          _ ≤ ρ.rOut / 4 + ρ.rOut := by linarith
          _ = χ.rIn := by change ρ.rOut / 4 + ρ.rOut = (5 / 4) * ρ.rOut; ring
      simp [g_loc, χ.one_of_mem_closedBall hzt]
    · have ht_ge : ρ.rOut ≤ dist t 0 := by
        simpa [Metric.mem_ball] using ht
      have hρ0 : ρ.normed MeasureTheory.volume t = 0 := by
        simp [ContDiffBump.normed_def, ρ.zero_of_le_dist ht_ge]
      simp [hρ0]
  have hderiv_eq : iteratedFDeriv ℝ k (mollifyReg ρ f_ext) x =
      (ρ.normed MeasureTheory.volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume]
        iteratedFDeriv ℝ k g_loc) x := by
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ heq_nhd k).self_of_nhds]
    exact congrFun
      (hg_cpt.iteratedFDeriv_normed_convolution hg_smooth ρ (by exact_mod_cast le_top)) x
  set B : ℝ := (2 ^ (k + 1) * C_k) * lipOmegaSeminormOn ω f K * (ω dK / dK ^ k)
  have hB : 0 ≤ B := by
    have hL := lipOmegaSeminormOn_nonneg ω f K
    have hωd := hω.nonneg hdK.le
    positivity
  rw [hderiv_eq, convolution_def]
  calc
    ‖∫ t : EuclideanSpace ℝ (Fin d),
        ContinuousLinearMap.lsmul ℝ ℝ (ρ.normed MeasureTheory.volume t)
          (iteratedFDeriv ℝ k g_loc (x - t)) ∂MeasureTheory.volume‖
      ≤ ∫ t : EuclideanSpace ℝ (Fin d),
          ρ.normed MeasureTheory.volume t * B ∂MeasureTheory.volume := by
        refine MeasureTheory.norm_integral_le_of_norm_le (ρ.integrable_normed.mul_const B)
          (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [ContinuousLinearMap.lsmul_apply, norm_smul,
          Real.norm_of_nonneg (ρ.nonneg_normed t)]
        by_cases ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ.rOut
        · have hxt_in : x - t ∈ Metric.ball x χ.rIn := by
            rw [Metric.mem_ball, dist_eq_norm]
            have ht_norm : ‖t‖ < ρ.rOut := by
              simpa [dist_eq_norm] using Metric.mem_ball.mp ht
            calc
              ‖x - t - x‖ = ‖t‖ := by
                have : x - t - x = -t := by abel
                rw [this, norm_neg]
              _ < ρ.rOut := ht_norm
              _ < χ.rIn := by change ρ.rOut < (5 / 4) * ρ.rOut; linarith
          have hg_eq_f : g_loc =ᶠ[𝓝 (x - t)] f_ext := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hxt_in] with w hw
            simp [g_loc, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)]
          rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hg_eq_f k).self_of_nhds]
          have hdist_xt_x : dist (x - t) x ≤ dK / 2 := by
            rw [dist_eq_norm]
            have : x - t - x = -t := by abel
            rw [this, norm_neg]
            have ht_norm : ‖t‖ < ρ.rOut := by
              simpa [dist_eq_norm] using Metric.mem_ball.mp ht
            linarith
          have hd_lo : dK / 2 ≤ Metric.infDist (x - t) K := by
            have htri : dK ≤ Metric.infDist (x - t) K + dist x (x - t) :=
              Metric.infDist_le_infDist_add_dist
            rw [dist_comm] at htri
            linarith
          have hd_hi : Metric.infDist (x - t) K ≤ 2 * dK := by
            have htri : Metric.infDist (x - t) K ≤ dK + dist (x - t) x :=
              Metric.infDist_le_infDist_add_dist
            linarith
          have hdK2 : 0 < dK / 2 := half_pos hdK
          have hωd : 0 ≤ ω dK := hω.nonneg hdK.le
          have hxt_notK : x - t ∉ K :=
            (hK.isClosed.notMem_iff_infDist_pos hK_ne).mpr (by linarith)
          have hω_le : ω (Metric.infDist (x - t) K) ≤ 2 * ω dK :=
            (hω.monotoneOn Metric.infDist_nonneg (Set.mem_Ici.mpr (by positivity)) hd_hi).trans
              (hω.doubling hdK.le)
          have hpow_le : (dK / 2) ^ k ≤ Metric.infDist (x - t) K ^ k :=
            pow_le_pow_left₀ hdK2.le hd_lo k
          have hdiv_le : ω (Metric.infDist (x - t) K) / Metric.infDist (x - t) K ^ k ≤
              2 ^ (k + 1) * (ω dK / dK ^ k) := by
            have h1 : ω (Metric.infDist (x - t) K) / Metric.infDist (x - t) K ^ k ≤
                (2 * ω dK) / (dK / 2) ^ k :=
              div_le_div₀ (by positivity) hω_le (pow_pos hdK2 k) hpow_le
            have h2 : (2 * ω dK) / (dK / 2) ^ k = 2 ^ (k + 1) * (ω dK / dK ^ k) := by
              rw [div_pow, pow_succ]
              field_simp
            exact h1.trans_eq h2
          refine mul_le_mul_of_nonneg_left ((hCk_bound (x - t) hxt_notK).trans ?_)
            (ρ.nonneg_normed t)
          have hL := lipOmegaSeminormOn_nonneg ω f K
          calc
            C_k * lipOmegaSeminormOn ω f K *
                (ω (Metric.infDist (x - t) K) / Metric.infDist (x - t) K ^ k)
              ≤ C_k * lipOmegaSeminormOn ω f K * (2 ^ (k + 1) * (ω dK / dK ^ k)) :=
                mul_le_mul_of_nonneg_left hdiv_le (by positivity)
            _ = B := by dsimp [B]; ring
        · have ht_ge : ρ.rOut ≤ dist t 0 := by simpa [Metric.mem_ball] using ht
          have hρ0 : ρ.normed MeasureTheory.volume t = 0 := by
            simp [ContDiffBump.normed_def, ρ.zero_of_le_dist ht_ge]
          simp [hρ0]
    _ = B := by rw [MeasureTheory.integral_mul_const, ρ.integral_normed, one_mul]

private lemma norm_iteratedFDeriv_mollifyReg_large_radius {d : ℕ} {ω : ℝ → ℝ}
    (hω : IsContinuityModulus ω) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hK_ne : K.Nonempty)
    {f f_ext : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_anc a₀ : EuclideanSpace ℝ (Fin d)} {ℓ₀ : ℝ}
    (hext : IsSteinWhitneyExtension ω K f f_ext x_anc a₀ ℓ₀) {k : ℕ} (hk : 1 ≤ k)
    {C_lip : ℝ} (hClip_pos : 0 < C_lip)
    (hClip_le : Metric.modulusLipSeminorm ω f_ext ≤ C_lip * lipOmegaSeminormOn ω f K)
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ K)
    (hε_gt : Metric.infDist x K / 2 < ε) :
    ‖iteratedFDeriv ℝ k (mollifyReg (standardBump hε) f_ext) x‖ ≤
      (3 * C_lip * bumpDerivIntegral d k * 2 ^ k) *
        lipOmegaSeminormOn ω f K * (ω (Metric.infDist x K) / Metric.infDist x K ^ k) := by
  set dK : ℝ := Metric.infDist x K
  have hdK : 0 < dK := (hK.isClosed.notMem_iff_infDist_pos hK_ne).mp hx
  obtain ⟨x₀, hx₀, hdK_eq⟩ := hK.exists_infDist_eq_dist hK_ne x
  let ρ := standardBump (d := d) hε
  let g_shift : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f_ext z - f_ext x₀
  have hshift_sub : mollifyReg ρ g_shift =
      mollifyReg ρ f_ext - fun _ ↦ f_ext x₀ := by
    ext z
    simp only [mollifyReg_apply, Pi.sub_apply, convolution_def,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul, g_shift]
    have hi : MeasureTheory.ConvolutionExists (ρ.normed MeasureTheory.volume) f_ext
        (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume :=
      ρ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
        (ContinuousLinearMap.lsmul ℝ ℝ) ρ.integrable_normed.locallyIntegrable
        (hext.isModulusLipschitz.continuous hω)
    have hi_mul : MeasureTheory.Integrable
        (fun t : EuclideanSpace ℝ (Fin d) ↦ ρ.normed MeasureTheory.volume t * f_ext (z - t))
        MeasureTheory.volume := by
      simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using (hi z).integrable
    have h1 : (fun t : EuclideanSpace ℝ (Fin d) ↦
        ρ.normed MeasureTheory.volume t * (f_ext (z - t) - f_ext x₀)) =
        (fun t : EuclideanSpace ℝ (Fin d) ↦
          ρ.normed MeasureTheory.volume t * f_ext (z - t) -
            ρ.normed MeasureTheory.volume t * f_ext x₀) := by
      ext t; ring
    rw [h1, MeasureTheory.integral_sub hi_mul
      (ρ.integrable_normed.mul_const (f_ext x₀)),
      MeasureTheory.integral_mul_const, ρ.integral_normed, one_mul]
  have hconst_deriv : iteratedFDeriv ℝ k (fun _ : EuclideanSpace ℝ (Fin d) ↦ f_ext x₀) x = 0 :=
    congrFun (iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hk) (f_ext x₀)) x
  have hderiv_shift : iteratedFDeriv ℝ k (mollifyReg ρ f_ext) x =
      iteratedFDeriv ℝ k (mollifyReg ρ g_shift) x := by
    rw [hshift_sub, iteratedFDeriv_sub_apply
      ((contDiff_mollifyReg ρ
        (hext.isModulusLipschitz.continuous hω).locallyIntegrable).of_le
        (by exact_mod_cast le_top)).contDiffAt
      contDiffAt_const, hconst_deriv, sub_zero]
  have hflip : mollifyReg ρ g_shift =
      g_shift ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, MeasureTheory.volume]
        ρ.normed MeasureTheory.volume := by
    ext z
    simp only [mollifyReg_apply, convolution_flip]
  have hg_shift_cont : Continuous g_shift :=
    (hext.isModulusLipschitz.continuous hω).sub continuous_const
  have hright :=
    (ρ.hasCompactSupport_normed (μ := MeasureTheory.volume)).iteratedFDeriv_convolution_right
      (μ := MeasureTheory.volume) ((ContinuousLinearMap.lsmul ℝ ℝ).flip)
      hg_shift_cont.locallyIntegrable
      ρ.contDiff_normed (n := k) (by exact_mod_cast le_top)
  have hL : 0 ≤ lipOmegaSeminormOn ω f K := lipOmegaSeminormOn_nonneg ω f K
  have hωε : 0 ≤ ω ε := hω.nonneg hε.le
  set M_g : ℝ := (3 * C_lip) * lipOmegaSeminormOn ω f K * ω ε
  have hMg_nonneg : 0 ≤ M_g := by positivity
  have hbound_t : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
          (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ ℝ).comp
          ((ContinuousLinearMap.lsmul ℝ ℝ).flip))
        (g_shift (x - t)) (iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume) t)‖ ≤
        M_g * ‖iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume) t‖ := by
    intro t
    by_cases ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε
    · have hdist_xt_x0 : dist (x - t) x₀ ≤ 3 * ε := by
        have ht_norm : ‖t‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp ht
        calc
          dist (x - t) x₀ ≤ dist (x - t) x + dist x x₀ := dist_triangle (x - t) x x₀
          _ = ‖t‖ + dK := by
            rw [dist_eq_norm, ← hdK_eq]
            have : x - t - x = -t := by abel
            rw [this, norm_neg]
          _ ≤ ε + 2 * ε := by linarith
          _ = 3 * ε := by ring
      have hg_le : |g_shift (x - t)| ≤ M_g := by
        have h1 : |f_ext (x - t) - f_ext x₀| ≤
            Metric.modulusLipSeminorm ω f_ext * ω (dist (x - t) x₀) := by
          simpa only [Real.dist_eq] using
            Metric.dist_le_modulusLipSeminorm_mul hext.isModulusLipschitz (x - t) x₀
        have h2 : ω (dist (x - t) x₀) ≤ 3 * ω ε :=
          (hω.monotoneOn dist_nonneg (Set.mem_Ici.mpr (by positivity)) hdist_xt_x0).trans
            (by simpa using hω.nsmul_le 3 hε.le)
        calc
          |g_shift (x - t)| = |f_ext (x - t) - f_ext x₀| := rfl
          _ ≤ Metric.modulusLipSeminorm ω f_ext * ω (dist (x - t) x₀) := h1
          _ ≤ (C_lip * lipOmegaSeminormOn ω f K) * (3 * ω ε) :=
            mul_le_mul hClip_le h2 (hω.nonneg dist_nonneg) (by positivity)
          _ = M_g := by dsimp [M_g]; ring
      have hlin_norm : ‖((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
          (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ ℝ ∘SL
          (ContinuousLinearMap.lsmul ℝ ℝ).flip)
        (g_shift (x - t))) (iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume) t)‖ ≤
          |g_shift (x - t)| * ‖iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume) t‖ := by
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.compContinuousMultilinearMapL_apply]
        calc
          ‖ContinuousLinearMap.compContinuousMultilinearMap
              (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g_shift (x - t)))
              (iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume) t)‖
            ≤ ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g_shift (x - t))‖ *
                ‖iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume) t‖ :=
              ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
          _ ≤ |g_shift (x - t)| * ‖iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume) t‖ := by
              gcongr
              simp [ContinuousLinearMap.norm_smulRight_apply]
      exact hlin_norm.trans (mul_le_mul_of_nonneg_right hg_le (norm_nonneg _))
    · have ht_ge : ε ≤ dist t 0 := by simpa [Metric.mem_ball] using ht
      by_cases hgt : ε < dist t 0
      · set rt : ℝ := dist t 0 - ε
        have hrt : 0 < rt := sub_pos.mpr hgt
        have hρ_ev : ρ.normed MeasureTheory.volume =ᶠ[𝓝 t] 0 := by
          filter_upwards [Metric.ball_mem_nhds t hrt] with w hw
          have hw_ge : ε ≤ dist w 0 := by
            have htri : dist t 0 ≤ dist t w + dist w 0 := dist_triangle t w 0
            have htw : dist w t < rt := Metric.mem_ball.mp hw
            rw [dist_comm] at htw
            linarith
          simp [ContDiffBump.normed_def, ρ.zero_of_le_dist hw_ge]
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hρ_ev k).self_of_nhds, Pi.zero_def,
          congrFun (iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hk) (0 : ℝ)) t,
          Pi.zero_apply, map_zero, norm_zero]
        positivity
      · have heq_ε : dist t 0 = ε := le_antisymm (not_lt.mp hgt) ht_ge
        have hzero_t : iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume) t = 0 := by
          have hcont : Continuous (iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume)) :=
            ρ.contDiff_normed.continuous_iteratedFDeriv (by exact_mod_cast le_top)
          have hlim : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) • t) atTop (𝓝 t) := by
            have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
              simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
            simpa only [one_smul] using h1.smul (tendsto_const_nhds (x := t))
          have hseq : ∀ n : ℕ,
              iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume)
                ((1 + 1 / ((n : ℝ) + 1)) • t) = 0 := fun n ↦ by
            have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            have hc_gt : 1 < 1 + 1 / ((n : ℝ) + 1) := by linarith
            have hball_out : ((1 + 1 / ((n : ℝ) + 1)) • t) ∈
                (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε)ᶜ := by
              rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_smul,
                Real.norm_of_nonneg (by positivity), ← dist_zero_right, heq_ε]
              nlinarith
            have hev0 :
                ρ.normed MeasureTheory.volume =ᶠ[𝓝 ((1 + 1 / ((n : ℝ) + 1)) • t)] 0 := by
              filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hball_out]
                with w hw
              rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hw
              simp [ContDiffBump.normed_def, ρ.zero_of_le_dist hw.le]
            rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev0 k).self_of_nhds, Pi.zero_def]
            exact congrFun
              (iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hk) (0 : ℝ)) _
          have hseq_lim : Tendsto
              (fun n : ℕ ↦ iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume)
                ((1 + 1 / ((n : ℝ) + 1)) • t))
              atTop (𝓝 0) :=
            (tendsto_const_nhds (x := (0 : ContinuousMultilinearMap ℝ
              (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ))).congr fun n ↦ (hseq n).symm
          exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hlim) hseq_lim
        rw [hzero_t, map_zero, norm_zero]
        positivity
  have hcs : HasCompactSupport (iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume)) :=
    (ρ.hasCompactSupport_normed (μ := MeasureTheory.volume)).iteratedFDeriv k
  have hint_norm : MeasureTheory.Integrable
      (fun t : EuclideanSpace ℝ (Fin d) ↦
        ‖iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume) t‖) MeasureTheory.volume :=
    ((ρ.contDiff_normed.continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).integrable_of_hasCompactSupport hcs).norm
  have hconv_int : ‖iteratedFDeriv ℝ k (mollifyReg ρ g_shift) x‖ ≤
      M_g * ∫ t : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume) t‖ ∂MeasureTheory.volume := by
    rw [hflip, congrFun hright x, convolution_def]
    calc
      ‖∫ t : EuclideanSpace ℝ (Fin d),
          ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
              (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ ℝ ∘SL
              (ContinuousLinearMap.lsmul ℝ ℝ).flip)
            (g_shift t)) (iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume) (x - t))
            ∂MeasureTheory.volume‖
        ≤ ∫ t : EuclideanSpace ℝ (Fin d),
            M_g * ‖iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume) (x - t)‖
              ∂MeasureTheory.volume := by
          refine MeasureTheory.norm_integral_le_of_norm_le
            ((hint_norm.comp_sub_left x).const_mul M_g)
            (Filter.Eventually.of_forall fun t ↦ ?_)
          have ht := hbound_t (x - t)
          rwa [sub_sub_cancel] at ht
      _ = M_g * ∫ t : EuclideanSpace ℝ (Fin d),
            ‖iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume) (x - t)‖
              ∂MeasureTheory.volume :=
          MeasureTheory.integral_const_mul _ _
      _ = M_g * ∫ t : EuclideanSpace ℝ (Fin d),
            ‖iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume) t‖ ∂MeasureTheory.volume := by
          rw [MeasureTheory.integral_sub_left_eq_self
            (fun t ↦ ‖iteratedFDeriv ℝ k (ρ.normed MeasureTheory.volume) t‖)
            MeasureTheory.volume x]
  have hωd : 0 ≤ ω dK := hω.nonneg hdK.le
  have hscale_mod : ω ε / ε ^ k ≤ 2 ^ k * (ω dK / dK ^ k) := by
    have hdK2_pos : 0 < dK / 2 := half_pos hdK
    have hsec : ω ε / ε ≤ ω (dK / 2) / (dK / 2) :=
      hω.div_le_div_of_le hdK2_pos hε_gt.le
    have hω_half : ω (dK / 2) ≤ ω dK :=
      hω.monotoneOn hdK2_pos.le hdK.le (half_le_self hdK.le)
    have h1 : ω ε / ε ≤ 2 * (ω dK / dK) := by
      have hdiv1 : ω (dK / 2) / (dK / 2) ≤ ω dK / (dK / 2) :=
        div_le_div_of_nonneg_right hω_half hdK2_pos.le
      have hdiv2 : ω dK / (dK / 2) = 2 * (ω dK / dK) := by field_simp
      exact hsec.trans (hdiv1.trans_eq hdiv2)
    have h2 : (1 : ℝ) / ε ^ (k - 1) ≤ 2 ^ (k - 1) / dK ^ (k - 1) := by
      have hpow : (dK / 2) ^ (k - 1) ≤ ε ^ (k - 1) :=
        pow_le_pow_left₀ hdK2_pos.le hε_gt.le (k - 1)
      have hdiv := one_div_le_one_div_of_le (by positivity) hpow
      have heq : 1 / (dK / 2) ^ (k - 1) = 2 ^ (k - 1) / dK ^ (k - 1) := by
        rw [div_pow]; field_simp
      exact hdiv.trans_eq heq
    have hprod : (ω ε / ε) * (1 / ε ^ (k - 1)) ≤
        (2 * (ω dK / dK)) * (2 ^ (k - 1) / dK ^ (k - 1)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hLHS : (ω ε / ε) * (1 / ε ^ (k - 1)) = ω ε / ε ^ k := by
      have hk_eq : k = 1 + (k - 1) := (Nat.add_sub_of_le hk).symm
      conv_rhs => rw [hk_eq, pow_add, pow_one]
      field_simp
    have hRHS : (2 * (ω dK / dK)) * (2 ^ (k - 1) / dK ^ (k - 1)) = 2 ^ k * (ω dK / dK ^ k) := by
      have hk_eq : k = 1 + (k - 1) := (Nat.add_sub_of_le hk).symm
      conv_rhs => rw [hk_eq, pow_add, pow_add, pow_one, pow_one]
      field_simp
    rwa [hLHS, hRHS] at hprod
  rw [hderiv_shift]
  refine hconv_int.trans ?_
  rw [integral_norm_iteratedFDeriv_standardBump k hε]
  have hIk_nn : 0 ≤ bumpDerivIntegral d k := bumpDerivIntegral_nonneg d k
  calc
    M_g * (bumpDerivIntegral d k * ε⁻¹ ^ k)
      = (3 * C_lip * bumpDerivIntegral d k) * lipOmegaSeminormOn ω f K * (ω ε / ε ^ k) := by
        dsimp [M_g]; rw [inv_pow]; ring
    _ ≤ (3 * C_lip * bumpDerivIntegral d k) * lipOmegaSeminormOn ω f K *
          (2 ^ k * (ω dK / dK ^ k)) :=
        mul_le_mul_of_nonneg_left hscale_mod (by positivity)
    _ = (3 * C_lip * bumpDerivIntegral d k * 2 ^ k) *
          lipOmegaSeminormOn ω f K * (ω dK / dK ^ k) := by ring

private lemma norm_iteratedFDeriv_mollifyReg_with_consts {d : ℕ} {ω : ℝ → ℝ}
    (hω : IsContinuityModulus ω) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hK_ne : K.Nonempty)
    {f f_ext : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_anc a₀ : EuclideanSpace ℝ (Fin d)} {ℓ₀ : ℝ}
    (hext : IsSteinWhitneyExtension ω K f f_ext x_anc a₀ ℓ₀) {k : ℕ} (hk : 1 ≤ k)
    {C_lip C_k : ℝ} (hClip_pos : 0 < C_lip)
    (hClip_le : Metric.modulusLipSeminorm ω f_ext ≤ C_lip * lipOmegaSeminormOn ω f K)
    (hCk : 0 < C_k)
    (hCk_bound : ∀ x ∉ K, ‖iteratedFDeriv ℝ k f_ext x‖ ≤
      C_k * lipOmegaSeminormOn ω f K * (ω (Metric.infDist x K) / Metric.infDist x K ^ k))
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ K) :
    ‖iteratedFDeriv ℝ k (mollifyReg (standardBump hε) f_ext) x‖ ≤
      (2 ^ (k + 1) * C_k + 3 * C_lip * bumpDerivIntegral d k * 2 ^ k) *
        lipOmegaSeminormOn ω f K * (ω (Metric.infDist x K) / Metric.infDist x K ^ k) := by
  have hIk_nn : 0 ≤ bumpDerivIntegral d k := bumpDerivIntegral_nonneg d k
  have hL : 0 ≤ lipOmegaSeminormOn ω f K := lipOmegaSeminormOn_nonneg ω f K
  have hratio : 0 ≤ ω (Metric.infDist x K) / Metric.infDist x K ^ k :=
    div_nonneg (hω.nonneg Metric.infDist_nonneg) (pow_nonneg Metric.infDist_nonneg k)
  by_cases hsmall : (standardBump (d := d) hε).rOut ≤ Metric.infDist x K / 2
  · refine (norm_iteratedFDeriv_mollifyReg_small_radius hω hK hK_ne hext k hCk hCk_bound
      (standardBump hε) hx hsmall).trans ?_
    gcongr
    linarith [show 0 ≤ 3 * C_lip * bumpDerivIntegral d k * 2 ^ k by positivity]
  · push Not at hsmall
    change ε > Metric.infDist x K / 2 at hsmall
    refine (norm_iteratedFDeriv_mollifyReg_large_radius hω hK hK_ne hext hk
      hClip_pos hClip_le hε hx hsmall).trans ?_
    gcongr
    linarith [show 0 ≤ 2 ^ (k + 1) * C_k by positivity]

/-- Scale-uniform iterated derivative bound on $\mathbb{R}^d \setminus K$ for the mollified
Whitney extension $f_\varepsilon = \rho_\varepsilon \ast \widetilde{f}$
($k \ge 1$, $\varepsilon > 0$):
$\|\nabla^k f_\varepsilon(x)\| \le C_k' \|f\|_{\omega, K} \, \omega(\mathrm{dist}(x, K)) /
\mathrm{dist}(x, K)^k$, with $C_k' > 0$ independent of $x \notin K$ and $\varepsilon > 0$. -/
theorem norm_iteratedFDeriv_mollifyReg_le {d : ℕ} {ω : ℝ → ℝ}
    (hω : IsContinuityModulus ω) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hK_ne : K.Nonempty)
    {f f_ext : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ a₀ : EuclideanSpace ℝ (Fin d)} {ℓ₀ : ℝ}
    (hext : IsSteinWhitneyExtension ω K f f_ext x₀ a₀ ℓ₀) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C_k' > 0, ∀ {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin d)}, x ∉ K →
      ‖iteratedFDeriv ℝ k (mollifyReg (standardBump hε) f_ext) x‖ ≤
        C_k' * lipOmegaSeminormOn ω f K *
          (ω (Metric.infDist x K) / Metric.infDist x K ^ k) := by
  obtain ⟨C_k, hCk, hCk_bound⟩ := hext.iteratedFDeriv_le k hk
  obtain ⟨C_lip, hClip, hClip_le⟩ := hext.seminorm_le
  have hIk_nn : 0 ≤ bumpDerivIntegral d k := bumpDerivIntegral_nonneg d k
  refine ⟨2 ^ (k + 1) * C_k + 3 * C_lip * bumpDerivIntegral d k * 2 ^ k, by positivity,
    fun {ε} hε {x} hx ↦ ?_⟩
  exact norm_iteratedFDeriv_mollifyReg_with_consts hω hK hK_ne hext hk
    hClip hClip_le hCk hCk_bound hε hx

/-- Unconditional Section 2.2 smooth mollified Whitney regularization (`AP_RD.tex:198-234`):
given compact $K \subseteq \mathrm{int}(R_0)$ with $\ell_0 > 1$, there exist constants $C > 0$
and $C_k' > 0$ ($k \in \mathbb{N}$) depending only on $(d, K, a_0, \ell_0)$ such that for every
modulus $\omega$, $f \in \mathrm{Lip}_\omega(K)$, and $x_0 \in K$, an anchored Whitney extension
`f_ext` exists and its mollifications $f_\varepsilon = \rho_\varepsilon \ast f_{\mathrm{ext}}$
satisfy all Section 2.2 bounds and small-scale support containment in $\mathrm{int}(R_0)$. -/
theorem exists_mollifyReg_iteratedFDeriv_le {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {a₀ : EuclideanSpace ℝ (Fin d)} {ℓ₀ : ℝ} (hℓ₀ : 1 < ℓ₀)
    (hKR₀ : K ⊆ interior (Metric.axisCube a₀ ℓ₀)) :
    ∃ C : ℝ, 0 < C ∧ ∃ C_reg : ℕ → ℝ, (∀ k : ℕ, 0 < C_reg k) ∧
      ∀ (ω : ℝ → ℝ), IsContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), IsLipOmegaOn ω f K →
      ∀ x₀ ∈ K, ∃ f_ext : EuclideanSpace ℝ (Fin d) → ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧
        IsSteinWhitneyExtension ω K f f_ext x₀ a₀ ℓ₀ ∧
        (∀ {ε : ℝ} (hε : 0 < ε),
          ContDiff ℝ (⊤ : ℕ∞) (mollifyReg (standardBump hε) f_ext) ∧
          HasCompactSupport (mollifyReg (standardBump hε) f_ext) ∧
          (ε < ε₀ → tsupport (mollifyReg (standardBump hε) f_ext) ⊆
            interior (Metric.axisCube a₀ ℓ₀)) ∧
          (∀ x : EuclideanSpace ℝ (Fin d),
            |mollifyReg (standardBump hε) f_ext x - f_ext x| ≤
              C * lipOmegaSeminormOn ω f K * ω ε) ∧
          Metric.modulusLipSeminorm ω (mollifyReg (standardBump hε) f_ext) ≤
            C * lipOmegaSeminormOn ω f K) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin d)}, x ∉ K →
          ‖iteratedFDeriv ℝ k (mollifyReg (standardBump hε) f_ext) x‖ ≤
            C_reg k * lipOmegaSeminormOn ω f K *
              (ω (Metric.infDist x K) / Metric.infDist x K ^ k)) := by
  obtain ⟨C, hC, C_deriv, hCderiv, hext_all⟩ :=
    exists_isSteinWhitneyExtension hK hℓ₀ hKR₀
  let C_reg : ℕ → ℝ := fun k ↦ 2 ^ (k + 1) * C_deriv k + 3 * C * bumpDerivIntegral d k * 2 ^ k
  have hCreg : ∀ k, 0 < C_reg k := fun k ↦ by
    have hCk := hCderiv k
    have hIk := bumpDerivIntegral_nonneg d k
    positivity
  refine ⟨C, hC, C_reg, hCreg, fun ω hω f hf x₀ hx₀ ↦ ?_⟩
  obtain ⟨f_ext, hext, hf_sem, hf_deriv⟩ := hext_all ω hω f hf x₀ hx₀
  obtain ⟨ε₀, hε₀, hthick_sub⟩ :=
    hext.hasCompactSupport.isCompact.exists_thickening_subset_open isOpen_interior
      hext.tsupport_subset
  refine ⟨f_ext, ε₀, hε₀, hext, fun {ε} hε ↦ ?_, fun k hk {ε} hε {x} hx ↦ ?_⟩
  · refine ⟨contDiff_mollifyReg _ (hext.isModulusLipschitz.continuous hω).locallyIntegrable,
      hasCompactSupport_mollifyReg _ hext.hasCompactSupport, fun hε_lt ↦ ?_, fun x ↦ ?_, ?_⟩
    · refine (tsupport_mollifyReg_subset_cthickening (standardBump hε) f_ext).trans ?_
      refine (Metric.cthickening_subset_thickening (δ₁ := (⟨ε, hε.le⟩ : ℝ≥0)) ?_
        (tsupport f_ext)).trans hthick_sub
      exact hε_lt
    · exact (norm_mollifyReg_sub_le hω (standardBump hε) hext.isModulusLipschitz x).trans
        (mul_le_mul_of_nonneg_right hf_sem (hω.nonneg hε.le))
    · exact (modulusLipSeminorm_mollifyReg_le hω (standardBump hε)
        hext.isModulusLipschitz).2.trans hf_sem
  · exact norm_iteratedFDeriv_mollifyReg_with_consts hω hK ⟨x₀, hx₀⟩ hext hk
      hC hf_sem (hCderiv k) (hf_deriv k hk) hε hx

end IteratedFDerivMollify

/-- Unconditional $C^\infty_c$ anchored approximation on compact sets: for compact $K$ inside a
bounded open set $U \subseteq \mathbb{R}^d$, there exist $C_{\mathrm{ext}} \ge 0$ and
$\varepsilon_0 > 0$ depending only on $(K, U)$ such that for every modulus $\omega$, every
$f \in \mathrm{Lip}_\omega(K)$, every $x_0 \in K$, and every $0 < \varepsilon < \varepsilon_0$,
there exists $g_\varepsilon \in C^\infty_c(U)$ approximating $f - f(x_0)$ on $K$ to order
$C_{\mathrm{ext}} \|f\|_{\omega, K} \omega(\varepsilon)$ with
$\|g_\varepsilon\|_\omega \le C_{\mathrm{ext}} \|f\|_{\omega, K}$. -/
theorem exists_smooth_compact_approx {d : ℕ}
    {K U : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hKU : K ⊆ U) :
    ∃ C_ext : ℝ, ∃ ε₀ : ℝ, 0 ≤ C_ext ∧ 0 < ε₀ ∧
      ∀ (ω : ℝ → ℝ), IsContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), IsLipOmegaOn ω f K →
      ∀ x₀ ∈ K, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ g_ε : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) g_ε ∧ HasCompactSupport g_ε ∧ tsupport g_ε ⊆ U ∧
          (∀ x ∈ K, |g_ε x - (f x - f x₀)| ≤ C_ext * lipOmegaSeminormOn ω f K * ω ε) ∧
          Metric.IsModulusLipschitz ω g_ε ∧
          Metric.modulusLipSeminorm ω g_ε ≤ C_ext * lipOmegaSeminormOn ω f K :=
  Metric.exists_contDiff_extension_sub_approx hK hU hU_bdd hKU

/-! ### Section 2.3: Interior Gradient Estimates for Harmonic Functions -/

/-- Interior gradient estimate for harmonic functions on Euclidean balls in $\mathbb{R}^d$:
there exists a dimensional constant $C_d > 0$ such that for any function $u$ harmonic on
$B(x, r)$ ($r > 0$) with $|u(y) - u(x)| \le M$ on $B(x, r)$, one has
$\|\nabla u(x)\| \le C_d M / r$. -/
theorem exists_norm_fderiv_harmonicOnNhd_ball_le (d : ℕ) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) {r M : ℝ},
        0 < r → 0 ≤ M →
        InnerProductSpace.HarmonicOnNhd u (Metric.ball x r) →
        (∀ y ∈ Metric.ball x r, |u y - u x| ≤ M) →
        ‖fderiv ℝ u x‖ ≤ C_d * (M / r) := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
    (F := ℝ) (μ := MeasureTheory.volume) (0 : EuclideanSpace ℝ (Fin d))
    (r := 0) (R := 1) zero_lt_one
  set V₁ : ℝ := MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁ : 0 < V₁ := by
    dsimp [V₁]
    rw [MeasureTheory.measureReal_def]
    exact ENNReal.toReal_pos
      (Metric.measure_ball_pos MeasureTheory.volume 0 zero_lt_one).ne'
      MeasureTheory.measure_ball_lt_top.ne
  set C_d : ℝ := ((C₀ : ℝ) + 1) * V₁
  refine ⟨C_d, by positivity, fun u x r M hr hM hu hbound ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ u (x + r • z) - u x
  have hv_harm : InnerProductSpace.HarmonicOnNhd v (Metric.ball 0 1) :=
    ((TauCeti.harmonicOnNhd_comp_const_add_smul_ball_iff x hr).mpr hu).sub
      (InnerProductSpace.harmonicOnNhd_const (u x))
  have hv_cont : ContinuousOn v (Metric.ball 0 1) := fun z hz ↦
    ((hv_harm z hz).1.differentiableAt two_ne_zero).continuousAt.continuousWithinAt
  have hv_le : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖v z‖ ≤ M := by
    intro z hz
    have hmem : x + r • z ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le]
      have hz1 : ‖z‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      nlinarith
    simpa only [v, Real.norm_eq_abs] using hbound (x + r • z) hmem
  have hv_int : MeasureTheory.IntegrableOn v (Metric.ball 0 1) MeasureTheory.volume :=
    MeasureTheory.IntegrableOn.of_bound MeasureTheory.measure_ball_lt_top
      (hv_cont.aestronglyMeasurable Metric.isOpen_ball.measurableSet) M
      ((MeasureTheory.ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hz ↦ hv_le _ hz)
  have hint_le : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖v z‖
      ∂MeasureTheory.volume ≤ M * V₁ := by
    calc
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖v z‖ ∂MeasureTheory.volume
        ≤ ∫ _z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, M ∂MeasureTheory.volume :=
          MeasureTheory.setIntegral_mono_on hv_int.norm
            (MeasureTheory.integrableOn_const
              (MeasureTheory.measure_ball_lt_top
                (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).ne)
            Metric.isOpen_ball.measurableSet hv_le
      _ = M * V₁ := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
  have hgrad_v : ‖fderiv ℝ v 0‖ ≤ (C₀ : ℝ) * (M * V₁) :=
    (hC₀ hv_harm hv_int 0 (Metric.mem_closedBall_self le_rfl)).2.trans
      (mul_le_mul_of_nonneg_left hint_le C₀.coe_nonneg)
  have hu_diff : DifferentiableAt ℝ u x :=
    (hu x (Metric.mem_ball_self hr)).1.differentiableAt two_ne_zero
  have hfderiv_v : fderiv ℝ v 0 = r • fderiv ℝ u x := by
    have hcomp : HasFDerivAt v ((fderiv ℝ u x).comp
        (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) 0 := by
      have h1 : HasFDerivAt (fun w ↦ u w - u x) (fderiv ℝ u x) (x + r • (0 :
          EuclideanSpace ℝ (Fin d))) := by
        simpa using hu_diff.hasFDerivAt.sub_const (u x)
      have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ x + r • z)
          (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0 :=
        ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin d))).const_smul r).const_add x
      exact h1.comp 0 h2
    rw [hcomp.fderiv]
    ext w
    simp
  rw [hfderiv_v, norm_smul, Real.norm_of_nonneg hr.le] at hgrad_v
  have hmul : r * ‖fderiv ℝ u x‖ ≤ C_d * M := by
    calc
      r * ‖fderiv ℝ u x‖ ≤ (C₀ : ℝ) * (M * V₁) := hgrad_v
      _ ≤ ((C₀ : ℝ) + 1) * V₁ * M := by nlinarith [mul_nonneg hM hV₁.le]
  rw [← mul_div_assoc, le_div_iff₀ hr]
  linarith

/-- Interior gradient estimate on $K_\delta$ deduced from $O(\|f\|_\omega\,\omega(2\delta))$
harmonic approximation on $K_{2\delta}$ (`AP_RD.tex:247-272`). -/
theorem exists_norm_fderiv_le_of_harmonic_approx_two_mul (d : ℕ) :
    ∃ C_grad : ℝ, 0 < C_grad ∧
      ∀ (ω : ℝ → ℝ), Real.IsContinuityModulus ω →
      ∀ (K : Set (EuclideanSpace ℝ (Fin d))) (f H : EuclideanSpace ℝ (Fin d) → ℝ) {C₀ δ : ℝ},
        0 ≤ C₀ → 0 < δ →
        Metric.IsModulusLipschitz ω f →
        InnerProductSpace.HarmonicOnNhd H (Metric.thickening (2 * δ) K) →
        (∀ y ∈ Metric.thickening (2 * δ) K,
          |f y - H y| ≤ C₀ * Metric.modulusLipSeminorm ω f * ω (2 * δ)) →
        ∀ x ∈ Metric.thickening δ K,
          ‖fderiv ℝ H x‖ ≤ C_grad * (2 * C₀ + 1) * Metric.modulusLipSeminorm ω f * (ω δ / δ) := by
  obtain ⟨C_d, hCd, hball⟩ := exists_norm_fderiv_harmonicOnNhd_ball_le d
  refine ⟨2 * C_d, by positivity, fun ω hω K f H C₀ δ hC₀ hδ hf hH happrox x hx ↦ ?_⟩
  have hball_sub : Metric.ball x δ ⊆ Metric.thickening (2 * δ) K := by
    intro y hy
    obtain ⟨z, hzK, hxz⟩ := Metric.mem_thickening_iff.mp hx
    refine Metric.mem_thickening_iff.mpr ⟨z, hzK, ?_⟩
    have hyx : dist y x < δ := Metric.mem_ball.mp hy
    linarith [dist_triangle y x z]
  have hx_2δ : x ∈ Metric.thickening (2 * δ) K := hball_sub (Metric.mem_ball_self hδ)
  set M : ℝ := 2 * (2 * C₀ + 1) * Metric.modulusLipSeminorm ω f * ω δ
  have hL : 0 ≤ Metric.modulusLipSeminorm ω f := Metric.modulusLipSeminorm_nonneg ω f
  have hωδ : 0 ≤ ω δ := hω.nonneg hδ.le
  have hM : 0 ≤ M := by positivity
  have hosc : ∀ y ∈ Metric.ball x δ, |H y - H x| ≤ M := by
    intro y hy
    have hy_2δ : y ∈ Metric.thickening (2 * δ) K := hball_sub hy
    have hyx_le : dist y x ≤ δ := (Metric.mem_ball.mp hy).le
    have h1 : |H y - f y| ≤ C₀ * Metric.modulusLipSeminorm ω f * ω (2 * δ) := by
      rw [abs_sub_comm]; exact happrox y hy_2δ
    have h2 : |f y - f x| ≤ Metric.modulusLipSeminorm ω f * ω (dist y x) := by
      simpa only [Real.dist_eq] using Metric.dist_le_modulusLipSeminorm_mul hf y x
    have h3 : |f x - H x| ≤ C₀ * Metric.modulusLipSeminorm ω f * ω (2 * δ) := happrox x hx_2δ
    have htri : |H y - H x| ≤ |H y - f y| + |f y - f x| + |f x - H x| := by
      have : H y - H x = (H y - f y) + (f y - f x) + (f x - H x) := by ring
      rw [this]
      calc
        |(H y - f y) + (f y - f x) + (f x - H x)|
          ≤ |(H y - f y) + (f y - f x)| + |f x - H x| := abs_add_le _ _
        _ ≤ |H y - f y| + |f y - f x| + |f x - H x| := by gcongr; exact abs_add_le _ _
    have h2δ : ω (2 * δ) ≤ 2 * ω δ := hω.doubling hδ.le
    have hωyx : ω (dist y x) ≤ ω δ := hω.monotoneOn dist_nonneg hδ.le hyx_le
    calc
      |H y - H x| ≤ |H y - f y| + |f y - f x| + |f x - H x| := htri
      _ ≤ C₀ * Metric.modulusLipSeminorm ω f * ω (2 * δ) +
            Metric.modulusLipSeminorm ω f * ω (dist y x) +
            C₀ * Metric.modulusLipSeminorm ω f * ω (2 * δ) :=
          add_le_add (add_le_add h1 h2) h3
      _ ≤ C₀ * Metric.modulusLipSeminorm ω f * (2 * ω δ) +
            Metric.modulusLipSeminorm ω f * ω δ +
            C₀ * Metric.modulusLipSeminorm ω f * (2 * ω δ) := by
          gcongr
      _ = (4 * C₀ + 1) * Metric.modulusLipSeminorm ω f * ω δ := by ring
      _ ≤ M := by
          dsimp [M]
          have : (4 * C₀ + 1) ≤ 2 * (2 * C₀ + 1) := by linarith
          nlinarith [mul_nonneg hL hωδ]
  refine (hball H x hδ hM (hH.mono hball_sub) hosc).trans_eq ?_
  dsimp [M]
  ring

/-! ### Section 2.4: Subcritical Dyadic Covering Lemma for Porous Sets -/

/-- **Porous dyadic covering lemma** (`Lemma \ref{l_cov}`, `AP_RD.tex:313-320`): for any
$K \subseteq \mathbb{R}^d$ ($d \ge 1$), there exist $\lambda \in [0, d)$ and $C_\lambda > 0$ such
that for every half-open coordinate cube `Metric.axisCube a ℓ` ($\ell > 0$) and every dyadic
level $j \in \mathbb{N}$, at most $C_\lambda 2^{j\lambda}$ level-$j$ dyadic subcubes intersect
$K$. -/
theorem porous_dyadic_covering_lemma {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Metric.IsVolumePorous K) :
    ∃ lam C_lam : ℝ, 0 ≤ lam ∧ lam < d ∧ 0 < C_lam ∧
      ∀ (a : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ}, 0 < ℓ → ∀ j : ℕ,
        ((Metric.dyadicCoverFinset a ℓ j K).card : ℝ) ≤ C_lam * (2 : ℝ) ^ ((j : ℝ) * lam) := by
  obtain ⟨lam, C_lam, hlam0, hlamd, hC, hcov⟩ := hK.exists_dyadicCoverFinset_card_le
  exact ⟨lam, C_lam, hlam0.le, hlamd, hC, hcov⟩

/-- Strict-positivity variant ($0 < \lambda < d$) of `porous_dyadic_covering_lemma`. -/
theorem porous_dyadic_covering_lemma_pos {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Metric.IsVolumePorous K) :
    ∃ lam C_lam : ℝ, 0 < lam ∧ lam < d ∧ 0 < C_lam ∧
      ∀ (a : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ}, 0 < ℓ → ∀ j : ℕ,
        ((Metric.dyadicCoverFinset a ℓ j K).card : ℝ) ≤ C_lam * (2 : ℝ) ^ ((j : ℝ) * lam) :=
  hK.exists_dyadicCoverFinset_card_le

end Papers.arxiv_2508_02798
