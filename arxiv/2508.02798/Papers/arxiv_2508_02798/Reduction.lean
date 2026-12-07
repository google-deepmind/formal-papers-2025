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

public import Papers.arxiv_2508_02798.Preliminaries

/-!
# Sufficiency and Reduction of Theorem 2 (`\ref{t2}`) to Smooth Compact Approximation

This module formalizes Remark 2, Section 2.3, and Remark 3 of Shirokov and Vasin
(`arXiv:2508.02798`):
- **Non-trivial modulus dichotomy** (`isPositiveContinuityModulus_of_exists_pos`): any modulus of
  continuity $\omega$ that is positive at a single point $t_0 > 0$ satisfies $\omega(t) > 0$ for
  all $t > 0$.
- **Remark 2 / Sufficiency of Theorem 2 (`\ref{t2}`)** (`HasC1SmallScaleApproxWith.isLipOmegaOn`,
  `HasHarmonicApproxWith.isLipOmegaOn`): for a compact set $K \subseteq \mathbb{R}^d$, a continuous
  function $f$ on $K$, and a non-trivial modulus of continuity $\omega$, quantitative
  $C^1$-smooth approximation on small $\delta$-neighborhoods $K_\delta$ (and in particular
  quantitative harmonic approximation at all scales) implies $f \in \mathrm{Lip}_\omega(K)$.
- **Remark 3** (`exists_harmonic_approx_all_scales_of_dyadic_seq`): uniform harmonic approximation
  along the dyadic sequence $\delta_j = \delta_0 2^{-j}$ ($j \in \mathbb{N}$) upgrades to uniform
  harmonic approximation at every scale $\delta \in (0, \delta_0)$ with constant $2M$.
- **Section 2.3 Reduction** (`hasHarmonicApproxWith_of_small_scale_smooth_approx`): for a porous
  compact $K \subseteq \mathbb{R}^d$, small-scale uniform harmonic approximation for
  $C^\infty_c(U)$ test functions on open balls $U \supseteq K$ yields constants $C_1, C_2 \ge 0$
  independent of $\omega$, $f$, and $\delta$ such that every $f \in \mathrm{Lip}_\omega(K)$
  satisfies `HasHarmonicApproxWith (C₁ * lipOmegaSeminormOn ω f K) (C₂ * lipOmegaSeminormOn ω f K)
  ω K f`.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2508_02798

/-! ### Non-Trivial Moduli and Remark 2 (Sufficiency Condition of Theorem 2 (`\ref{t2}`)) -/

/-- Any modulus of continuity $\omega$ that is strictly positive at some $t_0 > 0$ is strictly
positive on all of $(0, \infty)$. -/
theorem isPositiveContinuityModulus_of_exists_pos {ω : ℝ → ℝ}
    (hω : IsContinuityModulus ω) (hpos : ∃ t₀ : ℝ, 0 < t₀ ∧ 0 < ω t₀) :
    IsPositiveContinuityModulus ω := by
  refine ⟨hω, ?_⟩
  rcases hω.zero_or_pos with hzero | hpos_all
  · obtain ⟨t₀, ht₀, hωt₀⟩ := hpos
    exact absurd (hzero t₀ ht₀.le) hωt₀.ne'
  · exact hpos_all

/-- **Remark 2** (`AP_RD.tex:161-164`): for a compact set $K \subseteq \mathbb{R}^d$, a
continuous function $f$ on $K$, and a non-trivial modulus of continuity $\omega$, quantitative
$C^1$-smooth approximation on sufficiently small $\delta$-neighborhoods $K_\delta$ with unnormalized
rates $(M_1, M_2)$ implies $f \in \mathrm{Lip}_\omega(K)$. -/
theorem HasC1SmallScaleApproxWith.isLipOmegaOn {d : ℕ} {M₁ M₂ δ₀ : ℝ} {ω : ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_approx : HasC1SmallScaleApproxWith M₁ M₂ δ₀ ω K f)
    (hω : IsPositiveContinuityModulus ω)
    (hK : IsCompact K) (hf_cont : ContinuousOn f K) :
    IsLipOmegaOn ω f K := by
  obtain ⟨hM₁, hM₂, hδ₀, happrox⟩ := hf_approx
  refine (Metric.isModulusLipschitzOn_of_approx_small_of_isCompact hω.1 hK hf_cont
    hM₁ hM₂ hδ₀ (hω.2 δ₀ hδ₀) ?_).1
  intro δ hδ hδ_lt
  obtain ⟨g_δ, hg_diff, hg_err, hg_grad⟩ := happrox δ hδ hδ_lt
  refine ⟨g_δ, hg_diff, fun x hx ↦ ?_, hg_grad⟩
  simpa only [Real.dist_eq] using hg_err x hx

/-- **Sufficiency direction of Theorem 2 (`\ref{t2}`)** (`AP_RD.tex:145-164`): for a compact set
$K \subseteq \mathbb{R}^d$, a continuous function $f$ on $K$, and a non-trivial modulus of
continuity $\omega$, quantitative harmonic approximation on all $\delta$-neighborhoods $K_\delta$
implies $f \in \mathrm{Lip}_\omega(K)$. -/
theorem HasHarmonicApproxWith.isLipOmegaOn {d : ℕ} {M₁ M₂ : ℝ} {ω : ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_approx : HasHarmonicApproxWith M₁ M₂ ω K f)
    (hω : IsPositiveContinuityModulus ω)
    (hK : IsCompact K) (hf_cont : ContinuousOn f K) :
    IsLipOmegaOn ω f K :=
  hf_approx.hasC1SmallScaleApproxWith.isLipOmegaOn hω hK hf_cont

/-! ### Remark 3: Dyadic Sequence Upgrade to All Small Scales -/

/-- **Remark 3** (`AP_RD.tex:273-275`): if $f$ admits uniform harmonic approximations on
$K_{\delta_j}$ along the dyadic sequence $\delta_j = \delta_0 2^{-j}$ ($j \in \mathbb{N}$) with
rate $M\,\omega(\delta_j)$ ($M \ge 0$), then for every $\delta \in (0, \delta_0)$ there exists
$F_\delta$ harmonic on $K_\delta$ satisfying
$\sup_{K_\delta} |f - F_\delta| \le 2M\,\omega(\delta)$. -/
theorem exists_harmonic_approx_all_scales_of_dyadic_seq {d : ℕ} {ω : ℝ → ℝ}
    (hω : IsContinuityModulus ω) (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {δ₀ M : ℝ} (hδ₀ : 0 < δ₀) (hM : 0 ≤ M)
    (hseq : ∀ j : ℕ,
      ∃ F_j : EuclideanSpace ℝ (Fin d) → ℝ,
        InnerProductSpace.HarmonicOnNhd F_j (Metric.thickening (δ₀ * (2⁻¹ : ℝ) ^ j) K) ∧
        ∀ x ∈ Metric.thickening (δ₀ * (2⁻¹ : ℝ) ^ j) K,
          |f x - F_j x| ≤ M * ω (δ₀ * (2⁻¹ : ℝ) ^ j)) :
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ F_δ : EuclideanSpace ℝ (Fin d) → ℝ,
        InnerProductSpace.HarmonicOnNhd F_δ (Metric.thickening δ K) ∧
        ∀ x ∈ Metric.thickening δ K,
          |f x - F_δ x| ≤ (2 * M) * ω δ := by
  classical
  intro δ hδ hδ_lt
  have hex : ∃ n : ℕ, δ₀ ≤ (2 : ℝ) ^ n * δ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (δ₀ / δ) one_lt_two
    exact ⟨n, (div_lt_iff₀ hδ).mp hn |>.le⟩
  set m : ℕ := Nat.find hex
  have hm_spec : δ₀ ≤ (2 : ℝ) ^ m * δ := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, pow_zero, one_mul] at hm_spec
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hj_lt : (2 : ℝ) ^ j * δ < δ₀ := by
    have hmin := Nat.find_min hex (hj ▸ Nat.lt_succ_self j)
    push Not at hmin
    exact hmin
  set δ_j : ℝ := δ₀ * (2⁻¹ : ℝ) ^ j
  have h2inv_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ j := pow_pos (by norm_num) j
  have hδj_pos : 0 < δ_j := mul_pos hδ₀ h2inv_pos
  have hδ_le_δj : δ ≤ δ_j := by
    have hmul : ((2 : ℝ) ^ j * δ) * (2⁻¹ : ℝ) ^ j < δ₀ * (2⁻¹ : ℝ) ^ j :=
      mul_lt_mul_of_pos_right hj_lt h2inv_pos
    have hcancel : ((2 : ℝ) ^ j * δ) * (2⁻¹ : ℝ) ^ j = δ := by
      rw [mul_comm ((2 : ℝ) ^ j) δ, mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow,
        mul_one]
    exact (hcancel ▸ hmul).le
  have hδj_le_two_δ : δ_j ≤ 2 * δ := by
    rw [hj, pow_succ'] at hm_spec
    have hmul : δ₀ * (2⁻¹ : ℝ) ^ j ≤ (2 * (2 : ℝ) ^ j * δ) * (2⁻¹ : ℝ) ^ j :=
      mul_le_mul_of_nonneg_right hm_spec h2inv_pos.le
    have hcancel : (2 * (2 : ℝ) ^ j * δ) * (2⁻¹ : ℝ) ^ j = 2 * δ := by
      calc
        (2 * (2 : ℝ) ^ j * δ) * (2⁻¹ : ℝ) ^ j
          = (2 * δ) * ((2 : ℝ) ^ j * (2⁻¹ : ℝ) ^ j) := by ring
        _ = 2 * δ := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
    exact hmul.trans_eq hcancel
  obtain ⟨F_j, hF_harm, hF_err⟩ := hseq j
  refine ⟨F_j, hF_harm.mono (Metric.thickening_mono hδ_le_δj K), fun x hx ↦ ?_⟩
  have hx_j : x ∈ Metric.thickening δ_j K := Metric.thickening_mono hδ_le_δj K hx
  have hω_le : ω δ_j ≤ ω (2 * δ) :=
    hω.monotoneOn hδj_pos.le (by linarith : 0 ≤ 2 * δ) hδj_le_two_δ
  have hω_double : ω (2 * δ) ≤ 2 * ω δ := hω.doubling hδ.le
  calc
    |f x - F_j x| ≤ M * ω δ_j := hF_err x hx_j
    _ ≤ M * (2 * ω δ) := mul_le_mul_of_nonneg_left (hω_le.trans hω_double) hM
    _ = (2 * M) * ω δ := by ring

/-! ### Section 2.3: Reduction of Theorem 2 (`\ref{t2}`) to Smooth Compact Approximation -/

/-- **Section 2.3 reduction** (`AP_RD.tex:244-272`): for a porous compact
$K \subseteq \mathbb{R}^d$, if for every open ball $U = B(0, R) \supseteq K$ ($R > 1$) there exist
constants $C_{\mathrm{pr1}}, \delta_1$ depending only on $(d, K, R)$ such that every
$g \in C^\infty_c(U)$ admits harmonic approximations on $K_\delta$ ($0 < \delta < \delta_1$) with
$C_{\mathrm{pr1}}\|g\|_\omega\,\omega(\delta)$, then there exist $C_1, C_2 \ge 0$ depending only
on $(d, K)$ such that every modulus $\omega$ and every $f \in \mathrm{Lip}_\omega(K)$ satisfies
`HasHarmonicApproxWith (C₁ * lipOmegaSeminormOn ω f K) (C₂ * lipOmegaSeminormOn ω f K) ω K f`. -/
theorem hasHarmonicApproxWith_of_small_scale_smooth_approx {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsPorousCompact K)
    (hpr1 : ∀ R : ℝ, 1 < R → K ⊆ Metric.ball 0 R →
      ∃ C_pr1 δ₁ : ℝ, 0 ≤ C_pr1 ∧ 0 < δ₁ ∧
        ∀ (ω : ℝ → ℝ), IsPositiveContinuityModulus ω →
        ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → tsupport g ⊆ Metric.ball 0 R →
          ∀ δ : ℝ, 0 < δ → δ < δ₁ →
            ∃ H : EuclideanSpace ℝ (Fin d) → ℝ,
              InnerProductSpace.HarmonicOnNhd H (Metric.thickening δ K) ∧
              ∀ x ∈ Metric.thickening δ K,
                |g x - H x| ≤ C_pr1 * Metric.modulusLipSeminorm ω g * ω δ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (ω : ℝ → ℝ), IsContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), IsLipOmegaOn ω f K →
        HasHarmonicApproxWith
          (C₁ * lipOmegaSeminormOn ω f K) (C₂ * lipOmegaSeminormOn ω f K) ω K f := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨0, 0, le_rfl, le_rfl, fun ω _ f _ ↦ ⟨by simp, by simp, fun _ _ ↦ ?_⟩⟩
    refine ⟨fun _ ↦ 0, InnerProductSpace.harmonicOnNhd_const (0 : ℝ), ?_, ?_⟩
    · intro x hx
      exact False.elim hx
    · intro z hz
      simp at hz
  obtain ⟨R₀, hR₀⟩ := hK.1.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  set R : ℝ := max 2 (R₀ + 1)
  have hR_gt : 1 < R := by
    have : (2 : ℝ) ≤ R := le_max_left 2 (R₀ + 1)
    linarith
  have hKU : K ⊆ Metric.ball 0 R :=
    hR₀.trans (Metric.ball_subset_ball (by linarith [le_max_right 2 (R₀ + 1)]))
  obtain ⟨C_ext, ε₀, hC_ext, hε₀, hext⟩ :=
    exists_smooth_compact_approx hK.1 Metric.isOpen_ball Metric.isBounded_ball hKU
  obtain ⟨C_pr1, δ₁, hC_pr1, hδ₁, happrox_smooth⟩ := hpr1 R hR_gt hKU
  obtain ⟨C_grad, hC_grad, hgrad_est⟩ := exists_norm_fderiv_le_of_harmonic_approx_two_mul d
  set N : ℕ := Nat.ceil (4 * R / δ₁)
  set C₁ : ℝ := max (C_ext + 2 * C_pr1 * C_ext) (N : ℝ)
  set C₂ : ℝ := C_grad * (2 * C_pr1 + 1) * C_ext
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨C₁, C₂, hC₁, hC₂, fun ω hω f hf ↦ ?_⟩
  set L : ℝ := lipOmegaSeminormOn ω f K
  have hL : 0 ≤ L := lipOmegaSeminormOn_nonneg ω f K
  rcases hω.zero_or_pos with hzero | hpos
  · refine ⟨mul_nonneg hC₁ hL, mul_nonneg hC₂ hL, fun δ hδ ↦
      ⟨fun _ ↦ f x₀, InnerProductSpace.harmonicOnNhd_const (f x₀), ?_, ?_⟩⟩
    · intro x hx
      have hle := abs_sub_le_lipOmegaSeminormOn_mul hf hx hx₀
      rw [hzero (dist x x₀) dist_nonneg, mul_zero] at hle
      rw [hzero δ hδ.le, mul_zero]
      exact hle
    · intro z _
      have hfderiv_zero : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ f x₀) z = 0 := by simp
      rw [hfderiv_zero, norm_zero, hzero δ hδ.le, zero_div, mul_zero]
  · refine ⟨mul_nonneg hC₁ hL, mul_nonneg hC₂ hL, fun δ hδ ↦ ?_⟩
    have hωδ : 0 ≤ ω δ := hω.nonneg hδ.le
    rcases lt_or_ge δ (δ₁ / 2) with hδ_small | hδ_large
    · set ε : ℝ := min δ (ε₀ / 2)
      have hε_pos : 0 < ε := lt_min hδ (half_pos hε₀)
      have hε_le_δ : ε ≤ δ := min_le_left δ (ε₀ / 2)
      have hε_lt_ε₀ : ε < ε₀ := (min_le_right δ (ε₀ / 2)).trans_lt (half_lt_self hε₀)
      obtain ⟨g_ε, hg_smooth, hg_supp, hg_tsupp, hg_err, hg_lip, hg_norm⟩ :=
        hext ω hω f hf x₀ hx₀ ε hε_pos hε_lt_ε₀
      obtain ⟨H, hH_harm, hH_err⟩ :=
        happrox_smooth ω ⟨hω, hpos⟩ g_ε hg_smooth hg_supp hg_tsupp (2 * δ)
          (by linarith) (by linarith)
      refine ⟨fun x ↦ H x + f x₀, ?_, ?_, ?_⟩
      · exact (hH_harm.mono (Metric.thickening_mono (by linarith) K)).add
          (InnerProductSpace.harmonicOnNhd_const (f x₀))
      · intro x hx
        have hx_2δ : x ∈ Metric.thickening (2 * δ) K :=
          Metric.self_subset_thickening (by linarith : 0 < 2 * δ) K hx
        have hωε : ω ε ≤ ω δ := hω.monotoneOn hε_pos.le hδ.le hε_le_δ
        have hω2δ : ω (2 * δ) ≤ 2 * ω δ := hω.doubling hδ.le
        have h1 : |g_ε x - (f x - f x₀)| ≤ C_ext * L * ω δ :=
          (hg_err x hx).trans (mul_le_mul_of_nonneg_left hωε (mul_nonneg hC_ext hL))
        have h2 : |g_ε x - H x| ≤ (2 * C_pr1 * C_ext) * L * ω δ := by
          calc
            |g_ε x - H x| ≤ C_pr1 * Metric.modulusLipSeminorm ω g_ε * ω (2 * δ) := hH_err x hx_2δ
            _ ≤ C_pr1 * (C_ext * L) * (2 * ω δ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hg_norm hC_pr1) hω2δ
                (hω.nonneg (by linarith)) (mul_nonneg hC_pr1 (mul_nonneg hC_ext hL))
            _ = (2 * C_pr1 * C_ext) * L * ω δ := by ring
        have htri : |f x - (H x + f x₀)| ≤ |g_ε x - (f x - f x₀)| + |g_ε x - H x| := by
          have hdecomp : f x - (H x + f x₀) = (g_ε x - H x) - (g_ε x - (f x - f x₀)) := by ring
          rw [hdecomp]
          calc
            |(g_ε x - H x) - (g_ε x - (f x - f x₀))|
              ≤ |g_ε x - H x| + |g_ε x - (f x - f x₀)| := abs_sub _ _
            _ = |g_ε x - (f x - f x₀)| + |g_ε x - H x| := add_comm _ _
        calc
          |f x - (H x + f x₀)| ≤ |g_ε x - (f x - f x₀)| + |g_ε x - H x| := htri
          _ ≤ C_ext * L * ω δ + (2 * C_pr1 * C_ext) * L * ω δ := add_le_add h1 h2
          _ = (C_ext + 2 * C_pr1 * C_ext) * L * ω δ := by ring
          _ ≤ (C₁ * L) * ω δ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hL) hωδ
      · intro z hz
        have hfderiv_eq : fderiv ℝ (fun x ↦ H x + f x₀) z = fderiv ℝ H z :=
          fderiv_add_const (f x₀)
        rw [hfderiv_eq]
        have hgrad_H := hgrad_est ω hω K g_ε H hC_pr1 hδ hg_lip hH_harm hH_err z hz
        have hratio : 0 ≤ ω δ / δ := div_nonneg hωδ hδ.le
        calc
          ‖fderiv ℝ H z‖
            ≤ C_grad * (2 * C_pr1 + 1) * Metric.modulusLipSeminorm ω g_ε * (ω δ / δ) := hgrad_H
          _ ≤ C_grad * (2 * C_pr1 + 1) * (C_ext * L) * (ω δ / δ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hg_norm (by positivity)) hratio
          _ = (C₂ * L) * (ω δ / δ) := by dsimp [C₂]; ring
    · refine ⟨fun _ ↦ f x₀, InnerProductSpace.harmonicOnNhd_const (f x₀), ?_, ?_⟩
      · intro x hx
        have hx_ball : dist x 0 < R := Metric.mem_ball.mp (hKU hx)
        have hx₀_ball : dist 0 x₀ < R := by
          rw [dist_comm]
          exact Metric.mem_ball.mp (hKU hx₀)
        have hdist_le_2R : dist x x₀ ≤ 2 * R := by
          linarith [dist_triangle x 0 x₀]
        have hceil : 4 * R / δ₁ ≤ (N : ℝ) := Nat.le_ceil (4 * R / δ₁)
        have h2R_le : 2 * R ≤ (N : ℝ) * δ := by
          have h1 : 2 * R = (4 * R / δ₁) * (δ₁ / 2) := by
            field_simp [hδ₁.ne']
            ring
          have h2 : (4 * R / δ₁) * (δ₁ / 2) ≤ (N : ℝ) * δ :=
            mul_le_mul hceil hδ_large (by linarith) (Nat.cast_nonneg N)
          linarith
        have hdist_le : dist x x₀ ≤ (N : ℝ) * δ := hdist_le_2R.trans h2R_le
        have hω_le : ω (dist x x₀) ≤ (N : ℝ) * ω δ :=
          (hω.monotoneOn dist_nonneg (mul_nonneg (Nat.cast_nonneg N) hδ.le) hdist_le).trans
            (hω.nsmul_le N hδ.le)
        calc
          |f x - f x₀| ≤ L * ω (dist x x₀) := abs_sub_le_lipOmegaSeminormOn_mul hf hx hx₀
          _ ≤ L * ((N : ℝ) * ω δ) := mul_le_mul_of_nonneg_left hω_le hL
          _ = (N : ℝ) * L * ω δ := by ring
          _ ≤ (C₁ * L) * ω δ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hL) hωδ
      · intro z _
        have hfderiv_zero : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ f x₀) z = 0 := by simp
        rw [hfderiv_zero, norm_zero]
        have hratio : 0 ≤ ω δ / δ := div_nonneg hωδ hδ.le
        positivity

end Papers.arxiv_2508_02798
