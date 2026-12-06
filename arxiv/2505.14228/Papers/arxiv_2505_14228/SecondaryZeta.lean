module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramūnas Garunkštis, Athanasios Sourmelidis,
   Jörn Steuding, "The Lindelöf Hypothesis for Zeta Zero Ordinates", arXiv:2505.14228 (v1),
   https://arxiv.org/abs/2505.14228, DOI: https://doi.org/10.1007/s11139-025-01208-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2505_14228.StieltjesIntegration

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.TuringRH
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytic Continuation and Vertical Bounds for the Secondary Zeta Function

This module establishes the absolute convergence, meromorphic continuation, integration-by-parts
representation, vertical-line and strip growth bounds, and error-to-growth transfer on
$\mathrm{Re} s = 1/2$ for Delsarte's secondary zeta function $G(s) = \sum_{\gamma > 0} \gamma^{-s}$
(`arXiv:2505.14228v1`, lines 165–185 and 407–447).

## Main declarations

* `Papers.arxiv_2505_14228.summable_zetaZeroPosOrd_cpow`,
  `Papers.arxiv_2505_14228.integrableOn_rvmRemainder_cpow`,
  `Papers.arxiv_2505_14228.secondaryZeta_eq_cutoffSum_add_rem`,
  `Papers.arxiv_2505_14228.secondaryZeta_eq_secondaryZetaSeries`: convergence on
  $\mathrm{Re} s > 1$, integrability of $(S(u) + f(u)) u^{-s - 1}$, truncated decomposition
  $G(s) = \sum_{0 < \gamma < X} \gamma^{-s} + R_X(s)$, and Dirichlet series agreement.
* `Papers.arxiv_2505_14228.differentiableOn_secondaryZeta_integral`,
  `Papers.arxiv_2505_14228.differentiableOn_secondaryZeta`,
  `Papers.arxiv_2505_14228.secondaryZetaReg`,
  `Papers.arxiv_2505_14228.differentiableOn_secondaryZetaReg`,
  `Papers.arxiv_2505_14228.differentiableOn_update_sub_one_sq_mul_secondaryZeta`,
  `Papers.arxiv_2505_14228.secondaryZeta_eq_ibp`,
  `Papers.arxiv_2505_14228.exists_norm_secondaryZetaReg_le_of_half_le_re`,
  `Papers.arxiv_2505_14228.norm_secondaryZeta_le_of_one_lt_re`,
  `Papers.arxiv_2505_14228.exists_tsum_zetaZeroPosOrd_rpow_neg_le`,
  `Papers.arxiv_2505_14228.exists_norm_secondaryZeta_le_inv_sub_one_sq`: holomorphicity,
  removable singularity of $(s - 1)^2 G(s)$ at $s = 1$, Ivić's integrated-by-parts formula,
  polynomial growth on $\mathrm{Re} s \ge 1/2$, and $(c - 1)^{-2}$ vertical bound.
* `Papers.arxiv_2505_14228.zetaZeroCount_sub_le_of_le`,
  `Papers.arxiv_2505_14228.exists_norm_secondaryZetaCutoffRem_half_sq_le`,
  `Papers.arxiv_2505_14228.exists_norm_secondaryZeta_strip_le`,
  `Papers.arxiv_2505_14228.exists_norm_secondaryZeta_closed_right_strip_le`,
  `Papers.arxiv_2505_14228.exists_norm_secondaryZeta_one_le`,
  `Papers.arxiv_2505_14228.exists_norm_secondaryZeta_vertical_le`,
  `Papers.arxiv_2505_14228.exists_norm_secondaryZeta_half_le`,
  `Papers.arxiv_2505_14228.exists_norm_secondaryZeta_half_le_of_error_bound`,
  `Papers.arxiv_2505_14228.secondaryZeta_half_bound_of_zetaZeroOrdError_bound`: short-interval
  zero-count bound, $O(\log |t|)$ remainder bound at $X = t^2$, strip and vertical-line bounds up
  to $\sigma = 1$, and transfer from $\mathcal{E}(x, \tau)$ bounds to $G(1/2 + it)$ bounds.

## Source correspondence

- `arXiv_version.tex` (`arXiv:2505.14228v1`):
  - Lines 166–175 and Section 4 (Eq. (18), Eq. (19), lines 410–435).
  - Theorem 3 ($i) \Rightarrow ii)$, lines 178–185 and 436–447).
-/

public section

namespace Papers.arxiv_2505_14228

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators ENNReal Interval

/-! ### 1. Convergence, Integrability, Cutoff Identity, and Dirichlet-Series Agreement -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [le_iff_lt_or_eq]; left; rw [Real.lt_log_iff_exp_lt two_pos]
  have h1 : (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]

private lemma log_two_pi_le_two : Real.log (2 * Real.pi) ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.pi_lt_d20, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71)
    (by linarith [Real.exp_one_gt_d9] : (2.71 : ℝ) ≤ Real.exp 1) 2, he2]

private lemma abs_log_div_two_pi_le {u : ℝ} (hu : 1 ≤ u) :
    |Real.log (u / (2 * Real.pi))| ≤ Real.log u + 2 := by
  rw [Real.log_div (by linarith) (by positivity)]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (Real.log_nonneg hu),
    abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
  linarith [log_two_pi_le_two]

private lemma fourteen_lt_zetaZeroPosOrd (k : ℕ) : 14 < zetaZeroPosOrd k := by
  rw [zetaZeroPosOrd_def]
  have h := fourteen_lt_abs_im_zetaZeroVal (upperHalfZetaZeroEquivNat k).1
  rwa [abs_of_pos (upperHalfZetaZeroEquivNat k).2] at h

private lemma hasDerivAt_ofReal_cpow_of_pos {u : ℝ} (hu : 0 < u) (c : ℂ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ c) (c * (u : ℂ) ^ (c - 1)) u := by
  simpa using ((hasDerivAt_id (u : ℂ)).cpow_const (by simp [hu])).comp_ofReal

private lemma hasDerivAt_log_div_two_pi {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y : ℝ ↦ Real.log (y / (2 * Real.pi))) u⁻¹ u := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ((Real.hasDerivAt_log (div_pos hu h2pi).ne').comp u
    (by simpa using (hasDerivAt_id u).div_const (2 * Real.pi))).congr_deriv ?_
  field_simp [hu.ne', h2pi.ne']

private lemma hasDerivAt_riemannVonMangoldtMain {u : ℝ} (hu : 0 < u) :
    HasDerivAt riemannVonMangoldtMain ((1 / (2 * Real.pi)) * Real.log (u / (2 * Real.pi))) u := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfeq : riemannVonMangoldtMain =ᶠ[𝓝 u] fun y : ℝ ↦
      ((fun z ↦ z / (2 * Real.pi)) * (fun z ↦ Real.log (z / (2 * Real.pi)) - 1)) y + 7 / 8 := by
    filter_upwards [Ioi_mem_nhds hu] with y hy
    dsimp only [Pi.mul_apply]
    rw [riemannVonMangoldtMain_eq,
      show y / (2 * Real.pi * Real.exp 1) = (y / (2 * Real.pi)) / Real.exp 1 by ring,
      Real.log_div (div_pos hy h2pi).ne' (Real.exp_pos 1).ne', Real.log_exp]
  have h1 : HasDerivAt (fun y : ℝ ↦ y / (2 * Real.pi)) (1 / (2 * Real.pi)) u := by
    simpa using (hasDerivAt_id u).div_const (2 * Real.pi)
  refine (((h1.mul ((hasDerivAt_log_div_two_pi hu).sub_const 1)).add_const (7 / 8 : ℝ))
    |>.congr_of_eventuallyEq hfeq).congr_deriv (by field_simp [hu.ne', h2pi.ne']; ring)

private lemma measurable_rvmRemainder : Measurable rvmRemainder := by
  rw [funext rvmRemainder_def]
  refine (Nat.mono_cast.comp zetaZeroCount_mono).measurable.sub ?_
  rw [funext riemannVonMangoldtMain_eq]
  exact ((measurable_id.div_const _).mul
    (Real.measurable_log.comp (measurable_id.div_const _))).add measurable_const

private lemma integrableOn_log_mul_rpow_Ioi {σ X : ℝ} (hσ : 0 < σ) (hX : 1 ≤ X) :
    IntegrableOn (fun u : ℝ ↦ Real.log u * u ^ (-σ - 1)) (Set.Ioi X) volume ∧
      ∫ u in Set.Ioi X, Real.log u * u ^ (-σ - 1) =
        X ^ (-σ) * (Real.log X / σ + 1 / σ ^ 2) := by
  let g : ℝ → ℝ := fun u ↦ -u ^ (-σ) * (Real.log u / σ + 1 / σ ^ 2)
  have hderiv : ∀ u ∈ Set.Ici X, HasDerivAt g (Real.log u * u ^ (-σ - 1)) u := fun u hu ↦ by
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one (hX.trans hu)
    have d1 : HasDerivAt (fun y : ℝ ↦ -y ^ (-σ)) (σ * u ^ (-σ - 1)) u :=
      (Real.hasDerivAt_rpow_const (Or.inl hu0.ne')).neg.congr_deriv (by ring)
    have d2 : HasDerivAt (fun y : ℝ ↦ Real.log y / σ + 1 / σ ^ 2) (u⁻¹ / σ) u := by
      simpa using ((Real.hasDerivAt_log hu0.ne').div_const σ).add_const (1 / σ ^ 2)
    refine (d1.mul d2).congr_deriv ?_
    have hpow : -u ^ (-σ) * (u⁻¹ / σ) = -(u ^ (-σ - 1) / σ) := by
      rw [show -σ - 1 = -σ + (-1 : ℝ) by ring, Real.rpow_add hu0, Real.rpow_neg_one]; ring
    rw [hpow]; field_simp [hσ.ne']; ring
  have hnonneg : ∀ u ∈ Set.Ioi X, 0 ≤ Real.log u * u ^ (-σ - 1) := fun u hu ↦
    mul_nonneg (Real.log_nonneg (hX.trans hu.out.le)) (Real.rpow_nonneg (by linarith [hu.out]) _)
  have htend : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_rpow_neg_atTop (half_pos hσ)).const_mul (3 / σ ^ 2))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu0 : 0 < u := by linarith
    have hbr : Real.log u / σ + 1 / σ ^ 2 ≤ (3 / σ ^ 2) * u ^ (σ / 2) := by
      calc Real.log u / σ + 1 / σ ^ 2
          ≤ (u ^ (σ / 2) / (σ / 2)) / σ + (1 / σ ^ 2) * u ^ (σ / 2) :=
            add_le_add (div_le_div_of_nonneg_right (log_le_rpow_div hu (half_pos hσ)) hσ.le)
              (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hu (half_pos hσ).le))
        _ = (3 / σ ^ 2) * u ^ (σ / 2) := by field_simp [hσ.ne']; ring
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hu0 _),
      abs_of_nonneg (add_nonneg (div_nonneg (Real.log_nonneg hu) hσ.le) (by positivity))]
    exact (mul_le_mul_of_nonneg_left hbr (by positivity)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add hu0]; congr 2; ring)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]; dsimp [g]; ring

/-- Integrability of `(rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1)` on `(X, ∞)` for `X ≥ 1` and
`0 < s.re`. -/
theorem integrableOn_rvmRemainder_cpow {s : ℂ} (hs : 0 < s.re) {X : ℝ} (hX : 1 ≤ X) :
    IntegrableOn (fun u : ℝ ↦ (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1)) (Set.Ioi X) volume := by
  have hX0 : 0 < X := by linarith
  have hdom : IntegrableOn (fun u : ℝ ↦ (5 * Real.log u + 22) * u ^ (-s.re - 1))
      (Set.Ioi X) volume :=
    IntegrableOn.congr_fun
      (((integrableOn_log_mul_rpow_Ioi hs hX).1.const_mul 5).add
        ((integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) hX0).const_mul 22))
      (fun u _ ↦ by dsimp; ring) measurableSet_Ioi
  have hm2 : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1)) (Set.Ioi X) := fun u hu ↦
    (hasDerivAt_ofReal_cpow_of_pos (hX0.trans hu) _).continuousAt.continuousWithinAt
  refine hdom.mono'
    ((Complex.continuous_ofReal.measurable.comp measurable_rvmRemainder).aestronglyMeasurable.mul
      (hm2.aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (hX0.trans hu),
    show (-s - 1).re = -s.re - 1 by simp]
  exact mul_le_mul_of_nonneg_right (abs_rvmRemainder_le_of_one_le (hX.trans hu.out.le))
    (Real.rpow_nonneg (hX0.trans hu).le _)

private lemma norm_integral_rvmRemainder_cpow_le {s : ℂ} (hs : 0 < s.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖∫ u in Set.Ioi X, (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      X ^ (-s.re) * (5 * Real.log X / s.re + 5 / s.re ^ 2 + 22 / s.re) := by
  have hX0 : 0 < X := by linarith
  obtain ⟨hlog_int, hlog_eq⟩ := integrableOn_log_mul_rpow_Ioi hs hX
  have hrpow_int := integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) hX0
  have hrpow_eq : ∫ u in Set.Ioi X, u ^ (-s.re - 1) = X ^ (-s.re) / s.re := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hX0, show -s.re - 1 + 1 = -s.re by ring]; ring
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    (integrableOn_rvmRemainder_cpow hs hX).norm
    ((hlog_int.const_mul 5).add (hrpow_int.const_mul 22)) measurableSet_Ioi fun u hu ↦ ?_).trans_eq
    (by rw [Pi.add_def, integral_add (hlog_int.const_mul 5) (hrpow_int.const_mul 22),
          integral_const_mul, integral_const_mul, hlog_eq, hrpow_eq]; ring))
  dsimp only [Pi.add_apply]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (hX0.trans hu),
    show (-s - 1).re = -s.re - 1 by simp,
    show 5 * (Real.log u * u ^ (-s.re - 1)) + 22 * u ^ (-s.re - 1) =
      (5 * Real.log u + 22) * u ^ (-s.re - 1) by ring]
  exact mul_le_mul_of_nonneg_right (abs_rvmRemainder_le_of_one_le (hX.trans hu.le))
    (Real.rpow_nonneg (hX0.trans hu).le _)

/-- Absolute convergence of $\sum_{k=0}^\infty \gamma_k^{-s}$ on the half-plane `1 < s.re`. -/
theorem summable_zetaZeroPosOrd_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k : ℕ ↦ (zetaZeroPosOrd k : ℂ) ^ (-s)) := by
  rw [← summable_norm_iff]
  set σ : ℝ := s.re
  set p : ℝ := (1 + σ) / 2
  have hp1 : 1 < p := by dsimp [p]; linarith
  have hσ0 : 0 < σ := zero_lt_one.trans hs
  set δ : ℝ := 1 - p / σ
  have hδ0 : 0 < δ := by dsimp [δ]; rw [sub_pos, div_lt_one hσ0]; dsimp [p]; linarith
  refine Summable.of_norm_bounded_eventually
    (((Real.summable_one_div_nat_add_rpow 1 p).mpr hp1).mul_left (δ ^ (-σ))) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [tendsto_zetaZeroPosOrd_div.eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), eventually_ge_atTop 2] with k hk hk2
  have hk1 : (1 : ℝ) < (k : ℝ) + 1 := by exact_mod_cast (by omega : 1 < k + 1)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := zero_lt_one.trans hk1
  have hord_ge : δ * ((k : ℝ) + 1) ^ (p / σ) ≤ zetaZeroPosOrd k := by
    have h1 := ((lt_div_iff₀ (div_pos (mul_pos (by positivity) hk1_pos)
      (Real.log_pos hk1))).mp hk).le
    have hexp : ((k : ℝ) + 1) ^ (p / σ) * ((k : ℝ) + 1) ^ δ = (k : ℝ) + 1 := by
      rw [← Real.rpow_add hk1_pos, show p / σ + δ = 1 by dsimp [δ]; ring, Real.rpow_one]
    calc δ * ((k : ℝ) + 1) ^ (p / σ)
        = ((k : ℝ) + 1) / (((k : ℝ) + 1) ^ δ / δ) := by
          rw [div_div_eq_mul_div, eq_div_iff (Real.rpow_pos_of_pos hk1_pos δ).ne', mul_assoc,
            hexp, mul_comm]
      _ ≤ ((k : ℝ) + 1) / Real.log ((k : ℝ) + 1) :=
          div_le_div_of_nonneg_left hk1_pos.le (Real.log_pos hk1) (log_le_rpow_div hk1.le hδ0)
      _ ≤ (1 / 2) * (2 * Real.pi * ((k : ℝ) + 1) / Real.log ((k : ℝ) + 1)) := by
          rw [show (1 / 2) * (2 * Real.pi * ((k : ℝ) + 1) / Real.log ((k : ℝ) + 1)) =
            Real.pi * (((k : ℝ) + 1) / Real.log ((k : ℝ) + 1)) by ring]
          exact le_mul_of_one_le_left (div_nonneg hk1_pos.le (Real.log_pos hk1).le)
            (by linarith [Real.pi_gt_three])
      _ ≤ zetaZeroPosOrd k := h1
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    norm_cpow_eq_rpow_re_of_pos (zetaZeroPosOrd_pos k), neg_re, abs_of_pos hk1_pos]
  calc (zetaZeroPosOrd k) ^ (-σ)
      ≤ (δ * ((k : ℝ) + 1) ^ (p / σ)) ^ (-σ) := by
        rw [Real.rpow_neg (zetaZeroPosOrd_pos k).le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) σ)
          (Real.rpow_le_rpow (by positivity) hord_ge hσ0.le)
    _ = δ ^ (-σ) * (1 / ((k : ℝ) + 1) ^ p) := by
        rw [Real.mul_rpow hδ0.le (by positivity), ← Real.rpow_mul hk1_pos.le,
          show (p / σ) * (-σ) = -p by field_simp [hσ0.ne'], Real.rpow_neg hk1_pos.le, one_div]

private lemma secondaryZetaCutoffSum_eq_sum_posOrd (X : ℝ) (s : ℂ) :
    secondaryZetaCutoffSum X s =
      ∑ k ∈ Finset.range (zetaZeroCount X), (zetaZeroPosOrd k : ℂ) ^ (-s) := by
  classical
  rw [secondaryZetaCutoffSum_def]
  refine (Finset.sum_bij (fun k _ ↦ (upperHalfZetaZeroEquivNat k).1) ?_ ?_ ?_
    (fun k _ ↦ by rw [zetaZeroPosOrd_def])).symm
  · intro k hk
    rw [Finset.mem_range, ← zetaZeroPosOrd_lt_iff_lt_zetaZeroCount, zetaZeroPosOrd_def] at hk
    exact (finite_zetaZeroIdx_im_mem_Ioo 0 X).mem_toFinset.mpr ⟨(upperHalfZetaZeroEquivNat k).2, hk⟩
  · exact fun _ _ _ _ h ↦ upperHalfZetaZeroEquivNat.injective (Subtype.ext h)
  · intro i hi
    obtain ⟨hi0, hiX⟩ := (finite_zetaZeroIdx_im_mem_Ioo 0 X).mem_toFinset.mp hi
    refine ⟨upperHalfZetaZeroEquivNat.symm ⟨i, hi0⟩, Finset.mem_range.mpr ?_,
      congrArg Subtype.val (upperHalfZetaZeroEquivNat.apply_symm_apply ⟨i, hi0⟩)⟩
    rwa [← zetaZeroPosOrd_lt_iff_lt_zetaZeroCount, zetaZeroPosOrd_def,
      upperHalfZetaZeroEquivNat.apply_symm_apply]

private lemma weighted_cutoff_stieltjes {a X : ℝ} (ha0 : 0 < a) (ha14 : a ≤ 14) (haX : a ≤ X)
    (w : ZetaZeroIdx → ℂ) (s : ℂ) :
    ∑ i ∈ (finite_zetaZeroIdx_im_mem_Ioo 0 X).toFinset, w i * (((zetaZeroVal i).im : ℂ)) ^ (-s) =
      (∑ i ∈ (finite_zetaZeroIdx_im_mem_Ioo 0 X).toFinset, w i) * (X : ℂ) ^ (-s) +
        s * ∫ u in a..X,
          (∑ i ∈ (finite_zetaZeroIdx_im_mem_Ioo 0 u).toFinset, w i) * (u : ℂ) ^ (-s - 1) := by
  classical
  let F := (finite_zetaZeroIdx_im_mem_Ioo 0 X).toFinset
  have hstep : ∀ γ : ℝ, a ≤ γ → γ ≤ X →
      IntervalIntegrable (fun u : ℝ ↦ if γ < u then (u : ℂ) ^ (-s - 1) else 0) volume a X ∧
        s * (∫ u in a..X, if γ < u then (u : ℂ) ^ (-s - 1) else 0) =
          (γ : ℂ) ^ (-s) - (X : ℂ) ^ (-s) := fun γ hγa hγX ↦ by
    let g : ℝ → ℂ := fun u ↦ if γ < u then (u : ℂ) ^ (-s - 1) else 0
    have hgl : ∀ u ∈ Set.uIcc a γ, g u = 0 := fun u hu ↦ by
      rw [Set.uIcc_of_le hγa] at hu; simp [g, not_lt.mpr hu.2]
    have hil : IntervalIntegrable g volume a γ :=
      (intervalIntegrable_congr fun u hu ↦ hgl u (Set.uIoc_subset_uIcc hu)).mpr
        (intervalIntegrable_const (c := (0 : ℂ)))
    have hcont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1)) (Set.uIcc γ X) := fun u hu ↦ by
      rw [Set.uIcc_of_le hγX] at hu
      exact (hasDerivAt_ofReal_cpow_of_pos (ha0.trans_le (hγa.trans hu.1)) _)
        |>.continuousAt.continuousWithinAt
    have hgr : ∀ u ∈ Set.uIoc γ X, g u = (u : ℂ) ^ (-s - 1) := fun u hu ↦ by
      rw [Set.uIoc_of_le hγX] at hu; simp [g, hu.1]
    have hir : IntervalIntegrable g volume γ X :=
      (intervalIntegrable_congr hgr).mpr hcont.intervalIntegrable
    refine ⟨hil.trans hir, ?_⟩
    have hreq : ∫ u in γ..X, g u = ∫ u in γ..X, (u : ℂ) ^ (-s - 1) := by
      rw [intervalIntegral.integral_of_le hγX, intervalIntegral.integral_of_le hγX]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ hgr u (by rwa [Set.uIoc_of_le hγX])
    change s * ∫ u in a..X, g u = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hil hir,
      intervalIntegral.integral_congr hgl, intervalIntegral.integral_zero, zero_add, hreq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ -(y : ℂ) ^ (-s))
      (fun u hu ↦ by
        rw [Set.uIcc_of_le hγX] at hu
        exact (hasDerivAt_ofReal_cpow_of_pos (ha0.trans_le (hγa.trans hu.1)) (-s)).neg.congr_deriv
          (by ring)) (hcont.const_mul s).intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at hftc; linear_combination hftc
  have hsum_eq : ∀ u ∈ Set.uIcc a X,
      (∑ i ∈ (finite_zetaZeroIdx_im_mem_Ioo 0 u).toFinset, w i) * (u : ℂ) ^ (-s - 1) =
        ∑ i ∈ F, w i * (if (zetaZeroVal i).im < u then (u : ℂ) ^ (-s - 1) else 0) :=
    fun u hu ↦ by
      rw [Set.uIcc_of_le haX] at hu
      have hfilt : (finite_zetaZeroIdx_im_mem_Ioo 0 u).toFinset =
          F.filter (fun i ↦ (zetaZeroVal i).im < u) := by
        ext i; simp only [F, Finset.mem_filter, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioo]
        exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans_le hu.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
      rw [hfilt, Finset.sum_filter, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hbounds : ∀ i ∈ F, a ≤ (zetaZeroVal i).im ∧ (zetaZeroVal i).im ≤ X := fun i hi ↦ by
    obtain ⟨hi0, hiX⟩ := (finite_zetaZeroIdx_im_mem_Ioo 0 X).mem_toFinset.mp hi
    have h14 := fourteen_lt_abs_im_zetaZeroVal i; rw [abs_of_pos hi0] at h14
    exact ⟨by linarith, hiX.le⟩
  rw [intervalIntegral.integral_congr hsum_eq,
    intervalIntegral.integral_finsetSum fun i hi ↦
      (hstep _ (hbounds i hi).1 (hbounds i hi).2).1.const_mul (w i), Finset.mul_sum]
  have hterms : ∑ i ∈ F, s * (∫ u in a..X,
      w i * (if (zetaZeroVal i).im < u then (u : ℂ) ^ (-s - 1) else 0)) =
      ∑ i ∈ F, (w i * (((zetaZeroVal i).im : ℂ)) ^ (-s) - w i * (X : ℂ) ^ (-s)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm s (w i), mul_assoc,
        (hstep _ (hbounds i hi).1 (hbounds i hi).2).2, mul_sub]
  rw [hterms, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring

private lemma rvm_main_cutoff_ibp {X : ℝ} (hX : 1 ≤ X) {s : ℂ} (hs1 : s ≠ 1) :
    (riemannVonMangoldtMain X : ℂ) * (X : ℂ) ^ (-s) +
        s * (∫ u in (1 : ℝ)..X, (riemannVonMangoldtMain u : ℂ) * (u : ℂ) ^ (-s - 1)) =
      1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
        (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1)) + secondaryZetaConst -
        (((X : ℂ) ^ (1 - s)) / (2 * (Real.pi : ℂ) * (s - 1))) *
          (Real.log (X / (2 * Real.pi)) : ℂ) -
        ((X : ℂ) ^ (1 - s)) / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) := by
  have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hpi0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hpos : Set.uIcc 1 X ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le hX]; exact fun _ hu ↦ lt_of_lt_of_le zero_lt_one hu.1
  let A : ℝ → ℂ := fun y ↦ (riemannVonMangoldtMain y : ℂ) * (y : ℂ) ^ (-s) +
    (((y : ℂ) ^ (1 - s)) / (2 * (Real.pi : ℂ) * (s - 1))) * (Real.log (y / (2 * Real.pi)) : ℂ) +
    ((y : ℂ) ^ (1 - s)) / (2 * (Real.pi : ℂ) * (s - 1) ^ 2)
  have hderiv : ∀ u ∈ Set.uIcc 1 X,
      HasDerivAt A (-s * ((riemannVonMangoldtMain u : ℂ) * (u : ℂ) ^ (-s - 1))) u := fun u hu ↦ by
    have hu0 : 0 < u := hpos hu
    have d1 := (hasDerivAt_riemannVonMangoldtMain hu0).ofReal_comp.mul
      (hasDerivAt_ofReal_cpow_of_pos hu0 (-s))
    have d2a : HasDerivAt (fun y : ℝ ↦ ((y : ℂ) ^ (1 - s)) / (2 * (Real.pi : ℂ) * (s - 1)))
        (-(u : ℂ) ^ (-s) / (2 * (Real.pi : ℂ))) u :=
      ((hasDerivAt_ofReal_cpow_of_pos hu0 (1 - s)).div_const _).congr_deriv
        (by rw [show (1 - s) - 1 = -s by ring, show (1 - s : ℂ) = -(s - 1) by ring]
            field_simp [hsub1, hpi0])
    have d3 : HasDerivAt (fun y : ℝ ↦ ((y : ℂ) ^ (1 - s)) / (2 * (Real.pi : ℂ) * (s - 1) ^ 2))
        (-(u : ℂ) ^ (-s) / (2 * (Real.pi : ℂ) * (s - 1))) u :=
      ((hasDerivAt_ofReal_cpow_of_pos hu0 (1 - s)).div_const _).congr_deriv
        (by rw [show (1 - s) - 1 = -s by ring, show (1 - s : ℂ) = -(s - 1) by ring]
            field_simp [hsub1, hpi0])
    have hpow : (u : ℂ) ^ (1 - s) * ((u⁻¹ : ℝ) : ℂ) = (u : ℂ) ^ (-s) := by
      rw [ofReal_inv, ← cpow_neg_one, ← cpow_add _ _ (ofReal_ne_zero.mpr hu0.ne')]; congr 1; ring
    refine ((d1.add (d2a.mul (hasDerivAt_log_div_two_pi hu0).ofReal_comp)).add d3).congr_deriv ?_
    have hc1 : (((1 / (2 * Real.pi)) * Real.log (u / (2 * Real.pi)) : ℝ) : ℂ) * (u : ℂ) ^ (-s) +
        (-(u : ℂ) ^ (-s) / (2 * (Real.pi : ℂ))) * (Real.log (u / (2 * Real.pi)) : ℂ) = 0 := by
      push_cast; field_simp [hpi0]; ring
    have hc2 : (((u : ℂ) ^ (1 - s)) / (2 * (Real.pi : ℂ) * (s - 1))) * ((u⁻¹ : ℝ) : ℂ) +
        (-(u : ℂ) ^ (-s) / (2 * (Real.pi : ℂ) * (s - 1))) = 0 := by
      rw [div_mul_eq_mul_div, hpow]; ring
    linear_combination hc1 + hc2
  have hcont : ContinuousOn
      (fun u : ℝ ↦ -s * ((riemannVonMangoldtMain u : ℂ) * (u : ℂ) ^ (-s - 1)))
      (Set.uIcc 1 X) := fun u hu ↦
    (continuousAt_const.mul
      ((hasDerivAt_riemannVonMangoldtMain (hpos hu)).ofReal_comp.continuousAt.mul
        (hasDerivAt_ofReal_cpow_of_pos (hpos hu) _).continuousAt)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  have hM1 : (riemannVonMangoldtMain 1 : ℂ) = secondaryZetaConst := by
    rw [riemannVonMangoldtMain_eq, secondaryZetaConst_def]; congr 1
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show (1 : ℝ) / (2 * Real.pi * Real.exp 1) = (2 * Real.pi * Real.exp 1)⁻¹ from one_div _,
      Real.log_inv, Real.log_mul h2pi.ne' (Real.exp_pos 1).ne', Real.log_exp]
    field_simp [h2pi.ne']; ring
  have hA1 : A 1 = secondaryZetaConst -
      (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1)) +
      1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) := by
    dsimp [A]; rw [one_cpow, one_cpow, mul_one, hM1, one_div (2 * Real.pi), Real.log_inv,
      ofReal_neg]; ring
  rw [hA1] at hftc; dsimp [A] at hftc; linear_combination -hftc

/-- Exact truncated representation $G(s) = \sum_{0 < \gamma < X} \gamma^{-s} + R_X(s)$ for every
cutoff `X ≥ 1` and `s : ℂ` with `0 < s.re` and `s ≠ 1`. -/
theorem secondaryZeta_eq_cutoffSum_add_rem {X : ℝ} (hX : 1 ≤ X) {s : ℂ} (hs : 0 < s.re)
    (hs1 : s ≠ 1) :
    secondaryZeta s = secondaryZetaCutoffSum X s + secondaryZetaCutoffRem X s := by
  have hpos : Set.uIcc 1 X ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le hX]; exact fun _ hu ↦ lt_of_lt_of_le zero_lt_one hu.1
  have hint_R1 := integrableOn_rvmRemainder_cpow hs le_rfl
  have hint_RX := integrableOn_rvmRemainder_cpow hs hX
  have hint_R_int : IntervalIntegrable
      (fun u : ℝ ↦ (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1)) volume 1 X :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mpr
      (hint_R1.mono_set Set.Ioc_subset_Ioi_self)
  have hint_M_int : IntervalIntegrable
      (fun u : ℝ ↦ (riemannVonMangoldtMain u : ℂ) * (u : ℂ) ^ (-s - 1)) volume 1 X :=
    ContinuousOn.intervalIntegrable fun u hu ↦
      ((hasDerivAt_riemannVonMangoldtMain (hpos hu)).ofReal_comp.continuousAt.mul
        (hasDerivAt_ofReal_cpow_of_pos (hpos hu) _).continuousAt).continuousWithinAt
  have hcut : secondaryZetaCutoffSum X s = (zetaZeroCount X : ℂ) * (X : ℂ) ^ (-s) +
      s * ∫ u in (1 : ℝ)..X, (zetaZeroCount u : ℂ) * (u : ℂ) ^ (-s - 1) := by
    simpa [secondaryZetaCutoffSum_def, zetaZeroCount_eq_card] using
      weighted_cutoff_stieltjes zero_lt_one (by norm_num) hX (fun _ ↦ 1) s
  have hN_split : (∫ u in (1 : ℝ)..X, (zetaZeroCount u : ℂ) * (u : ℂ) ^ (-s - 1)) =
      (∫ u in (1 : ℝ)..X, (riemannVonMangoldtMain u : ℂ) * (u : ℂ) ^ (-s - 1)) +
        ∫ u in (1 : ℝ)..X, (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1) := by
    rw [← intervalIntegral.integral_add hint_M_int hint_R_int]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [rvmRemainder_def]; push_cast; ring
  have hNX : (zetaZeroCount X : ℂ) = (riemannVonMangoldtMain X : ℂ) + (rvmRemainder X : ℂ) := by
    rw [rvmRemainder_def]; push_cast; ring
  rw [secondaryZeta_def, hcut, secondaryZetaCutoffRem_def, hN_split,
    ← intervalIntegral.integral_interval_add_Ioi hint_R1 hint_RX, hNX]
  linear_combination -(rvm_main_cutoff_ibp hX hs1)

private lemma norm_secondaryZetaCutoffRem_le {X : ℝ} (hX : 1 ≤ X) {s : ℂ} (hs : 0 < s.re)
    (hs1 : s ≠ 1) :
    ‖secondaryZetaCutoffRem X s‖ ≤
      X ^ (1 - s.re) * ((Real.log X + 2) / (2 * Real.pi * ‖s - 1‖) +
        1 / (2 * Real.pi * ‖s - 1‖ ^ 2)) +
      X ^ (-s.re) * ((5 * Real.log X + 22) +
        ‖s‖ * (5 * Real.log X / s.re + 5 / s.re ^ 2 + 22 / s.re)) := by
  have hX0 : 0 < X := by linarith
  have hsub0 : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs1)
  have ht1 : ‖(((X : ℂ) ^ (1 - s)) / (2 * (Real.pi : ℂ) * (s - 1))) *
      (Real.log (X / (2 * Real.pi)) : ℂ)‖ ≤
      X ^ (1 - s.re) * ((Real.log X + 2) / (2 * Real.pi * ‖s - 1‖)) := by
    rw [norm_mul, norm_div, norm_cpow_eq_rpow_re_of_pos hX0, show (1 - s).re = 1 - s.re by simp,
      Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, div_mul_eq_mul_div,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_log_div_two_pi_le hX) (by positivity)) (by positivity)
  have ht2 : ‖((X : ℂ) ^ (1 - s)) / (2 * (Real.pi : ℂ) * (s - 1) ^ 2)‖ =
      X ^ (1 - s.re) * (1 / (2 * Real.pi * ‖s - 1‖ ^ 2)) := by
    rw [norm_div, norm_cpow_eq_rpow_re_of_pos hX0, show (1 - s).re = 1 - s.re by simp,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, norm_pow, mul_one_div]
  have ht3 : ‖(X : ℂ) ^ (-s) * (rvmRemainder X : ℂ)‖ ≤ X ^ (-s.re) * (5 * Real.log X + 22) := by
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hX0, neg_re, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_rvmRemainder_le_of_one_le hX) (by positivity)
  have ht4 : ‖s * ∫ u in Set.Ioi X, (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      X ^ (-s.re) * (‖s‖ * (5 * Real.log X / s.re + 5 / s.re ^ 2 + 22 / s.re)) := by
    rw [norm_mul, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_integral_rvmRemainder_cpow_le hs hX) (norm_nonneg s)
  rw [secondaryZetaCutoffRem_def]
  set tA := (((X : ℂ) ^ (1 - s)) / (2 * (Real.pi : ℂ) * (s - 1))) *
    (Real.log (X / (2 * Real.pi)) : ℂ)
  set tB := ((X : ℂ) ^ (1 - s)) / (2 * (Real.pi : ℂ) * (s - 1) ^ 2)
  set tC := (X : ℂ) ^ (-s) * (rvmRemainder X : ℂ)
  set tD := s * ∫ u in Set.Ioi X, (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1)
  linarith [norm_add_le (tA + tB - tC) tD, norm_sub_le (tA + tB) tC, norm_add_le tA tB]

/-- On the half-plane `1 < s.re` of absolute convergence, `secondaryZeta s` agrees with
`secondaryZetaSeries s`. -/
theorem secondaryZeta_eq_secondaryZetaSeries {s : ℂ} (hs : 1 < s.re) :
    secondaryZeta s = secondaryZetaSeries s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs; exact lt_irrefl 1 hs
  have hsum_tend : Tendsto (fun X : ℝ ↦ secondaryZetaCutoffSum X s) atTop
      (𝓝 (secondaryZetaSeries s)) := by
    rw [secondaryZetaSeries_def, funext (fun X ↦ secondaryZetaCutoffSum_eq_sum_posOrd X s)]
    exact (summable_zetaZeroPosOrd_cpow hs).hasSum.tendsto_sum_nat.comp tendsto_zetaZeroCount_atTop
  set δ : ℝ := (s.re - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set K : ℝ := (1 / δ + 2) / (2 * Real.pi * ‖s - 1‖) + 1 / (2 * Real.pi * ‖s - 1‖ ^ 2) +
    (5 / δ + 22) + ‖s‖ * (5 / (δ * s.re) + 5 / s.re ^ 2 + 22 / s.re)
  have hrem_tend : Tendsto (fun X : ℝ ↦ secondaryZetaCutoffRem X s) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_rpow_neg_atTop hδ).const_mul K)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hX0 : 0 < X := by linarith
    have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg hX
    have h1X : 1 ≤ X ^ δ := Real.one_le_rpow hX hδ.le
    have hlogX : Real.log X ≤ (1 / δ) * X ^ δ := (log_le_rpow_div hX hδ).trans_eq (by ring)
    have h5log : 5 * Real.log X ≤ (5 / δ) * X ^ δ :=
      (mul_le_mul_of_nonneg_left hlogX (by norm_num)).trans_eq (by ring)
    have hp1 : (Real.log X + 2) / (2 * Real.pi * ‖s - 1‖) + 1 / (2 * Real.pi * ‖s - 1‖ ^ 2) ≤
        ((1 / δ + 2) / (2 * Real.pi * ‖s - 1‖) + 1 / (2 * Real.pi * ‖s - 1‖ ^ 2)) * X ^ δ := by
      have ha : Real.log X + 2 ≤ (1 / δ + 2) * X ^ δ := by linarith
      have hb : (Real.log X + 2) / (2 * Real.pi * ‖s - 1‖) ≤
          ((1 / δ + 2) / (2 * Real.pi * ‖s - 1‖)) * X ^ δ := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right ha (by positivity)
      linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 1 / (2 * Real.pi * ‖s - 1‖ ^ 2)) h1X]
    have hp2 : (5 * Real.log X + 22) +
        ‖s‖ * (5 * Real.log X / s.re + 5 / s.re ^ 2 + 22 / s.re) ≤
        ((5 / δ + 22) + ‖s‖ * (5 / (δ * s.re) + 5 / s.re ^ 2 + 22 / s.re)) * X ^ δ := by
      have hb1 : 5 * Real.log X / s.re ≤ (5 / (δ * s.re)) * X ^ δ :=
        (div_le_div_of_nonneg_right h5log hs0.le).trans_eq (by field_simp [hδ.ne', hs0.ne'])
      nlinarith [norm_nonneg s, le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 22) h1X,
        le_mul_of_one_le_right (by positivity : 0 ≤ 5 / s.re ^ 2 + 22 / s.re) h1X]
    exact ((norm_secondaryZetaCutoffRem_le hX hs0 hs1).trans (add_le_add
      (mul_le_mul_of_nonneg_left hp1 (by positivity))
      (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hX (by linarith : -s.re ≤ 1 - s.re)) hp2
        (by positivity) (by positivity)))).trans_eq (by
      rw [show K * X ^ (-δ) = K * (X ^ (1 - s.re) * X ^ δ) by
        rw [← Real.rpow_add hX0]; congr 2; dsimp [δ]; ring]; dsimp [K]; ring)
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (by simpa using hsum_tend.add hrem_tend)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  exact secondaryZeta_eq_cutoffSum_add_rem hX hs0 hs1

/-! ### 2. Holomorphicity, Regularized Continuation, IBP Formula, and Vertical Bounds -/

/-- Holomorphicity of $\int_1^\infty (S(u) + f(u)) u^{-s - 1}\,du$ on `{s : ℂ | 0 < s.re}`. -/
theorem differentiableOn_secondaryZeta_integral :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ u in Set.Ioi (1 : ℝ), (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1))
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀; set δ : ℝ := s₀.re / 2; have hδ : 0 < δ := half_pos hs₀
  let V : Set ℂ := {s : ℂ | δ < s.re}
  have hV : V ∈ 𝓝 s₀ := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (by dsimp [V, δ]; linarith [hs₀.out])
  let μ : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  let F : ℂ → ℝ → ℂ := fun s u ↦ (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1)
  let F' : ℂ → ℝ → ℂ := fun s u ↦ -(Real.log u : ℂ) * (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1)
  set B : ℝ := (4 / δ) * (20 / δ + 22)
  have hm_rvm : AEStronglyMeasurable (fun u : ℝ ↦ (rvmRemainder u : ℂ)) μ :=
    (Complex.continuous_ofReal.measurable.comp measurable_rvmRemainder).aestronglyMeasurable
  have hm_log : AEStronglyMeasurable (fun u : ℝ ↦ -(Real.log u : ℂ)) μ :=
    (Complex.continuous_ofReal.measurable.comp Real.measurable_log).neg.aestronglyMeasurable
  have hm_cpow : ∀ s : ℂ, AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1)) μ := fun s ↦
    (ContinuousOn.aestronglyMeasurable fun u hu ↦
      (hasDerivAt_ofReal_cpow_of_pos (zero_lt_one.trans hu) _)
        |>.continuousAt.continuousWithinAt) measurableSet_Ioi
  have h_bound : ∀ᵐ u ∂μ, ∀ s ∈ V, ‖F' s u‖ ≤ B * u ^ (-δ / 2 - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hsV
    have hu1 : 1 ≤ u := hu.out.le; have hu0 : 0 < u := zero_lt_one.trans hu
    have hlog1 : Real.log u ≤ (4 / δ) * u ^ (δ / 4) :=
      (log_le_rpow_div hu1 (by positivity : 0 < δ / 4)).trans_eq (by ring)
    have hrvm1 : |rvmRemainder u| ≤ (20 / δ + 22) * u ^ (δ / 4) :=
      ((abs_rvmRemainder_le_of_one_le hu1).trans (add_le_add
        (mul_le_mul_of_nonneg_left hlog1 (by norm_num))
        (le_mul_of_one_le_right (by norm_num)
          (Real.one_le_rpow hu1 (by positivity : 0 ≤ δ / 4))))).trans_eq (by ring)
    dsimp [F']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hu1), norm_cpow_eq_rpow_re_of_pos hu0,
      show (-s - 1).re = -s.re - 1 by simp]
    exact (mul_le_mul (mul_le_mul hlog1 hrvm1 (abs_nonneg _) (by positivity))
      (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith [hsV.out] : -s.re - 1 ≤ -δ - 1))
      (by positivity) (by positivity)).trans_eq (by
        rw [show B * u ^ (-δ / 2 - 1) = B * (u ^ (δ / 4) * u ^ (δ / 4) * u ^ (-δ - 1)) by
          rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; congr 2; ring]; dsimp [B]; ring)
  have h_diff : ∀ᵐ u ∂μ, ∀ s ∈ V, HasDerivAt (F · u) (F' s u) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s _
    have hu0 : 0 < u := zero_lt_one.trans hu; have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu0.ne'
    have hd : HasDerivAt (fun w : ℂ ↦ (u : ℂ) ^ (-w - 1))
        ((u : ℂ) ^ (-s - 1) * (-(Real.log u : ℂ))) s := by
      rw [show (fun w : ℂ ↦ (u : ℂ) ^ (-w - 1)) =
        fun w : ℂ ↦ Complex.exp ((Real.log u : ℂ) * (-w - 1)) by
          ext w; rw [cpow_def_of_ne_zero hu_ne, ofReal_log hu0.le] ]
      refine (((hasDerivAt_id s).neg.sub_const 1).const_mul (Real.log u : ℂ)).cexp.congr_deriv ?_
      rw [cpow_def_of_ne_zero hu_ne, ofReal_log hu0.le]; dsimp; ring
    exact (hd.const_mul (rvmRemainder u : ℂ)).congr_deriv (by dsimp [F']; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV
    (Eventually.of_forall fun s ↦ hm_rvm.mul (hm_cpow s))
    (integrableOn_rvmRemainder_cpow hs₀ le_rfl) ((hm_log.mul hm_rvm).mul (hm_cpow s₀)) h_bound
    ((integrableOn_Ioi_rpow_of_lt (a := -δ / 2 - 1) (by linarith) zero_lt_one).const_mul B) h_diff)
    |>.2.differentiableAt.differentiableWithinAt

/-- Holomorphicity of `secondaryZeta` on `{s : ℂ | 0 < s.re ∧ s ≠ 1}`. -/
theorem differentiableOn_secondaryZeta :
    DifferentiableOn ℂ secondaryZeta {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  rw [funext secondaryZeta_def]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hd_id : DifferentiableOn ℂ (fun s : ℂ ↦ s - 1) {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
    differentiableOn_id.sub (differentiableOn_const 1)
  exact ((((differentiableOn_const 1).div ((differentiableOn_const _).mul (hd_id.pow 2))
    fun _ hs ↦ mul_ne_zero hpi (pow_ne_zero 2 (sub_ne_zero.mpr hs.2))).sub
      ((differentiableOn_const _).div ((differentiableOn_const _).mul hd_id)
        fun _ hs ↦ mul_ne_zero hpi (sub_ne_zero.mpr hs.2))).add (differentiableOn_const _)).add
    (differentiableOn_id.mul (differentiableOn_secondaryZeta_integral.mono fun _ hs ↦ hs.1))

/-- Regularized holomorphic function extending `(s - 1) ^ 2 * secondaryZeta s` across the double
pole at `s = 1` on `{s : ℂ | 0 < s.re}`, taking value `1 / (2 * π)` at `s = 1`. -/
noncomputable def secondaryZetaReg (s : ℂ) : ℂ :=
  1 / (2 * (Real.pi : ℂ)) - ((Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ))) * (s - 1) +
    (s - 1) ^ 2 * (secondaryZetaConst +
      s * ∫ u in Set.Ioi (1 : ℝ), (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1))

/-- Defining formula for `secondaryZetaReg`. -/
theorem secondaryZetaReg_def (s : ℂ) :
    secondaryZetaReg s =
      1 / (2 * (Real.pi : ℂ)) - ((Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ))) * (s - 1) +
        (s - 1) ^ 2 * (secondaryZetaConst +
          s * ∫ u in Set.Ioi (1 : ℝ), (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1)) := by rfl

@[simp, grind =]
theorem secondaryZetaReg_one : secondaryZetaReg 1 = 1 / (2 * (Real.pi : ℂ)) := by
  simp [secondaryZetaReg_def]

/-- Away from `s = 1`, `secondaryZetaReg s` equals `(s - 1) ^ 2 * secondaryZeta s`. -/
theorem secondaryZetaReg_eq_mul_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    secondaryZetaReg s = (s - 1) ^ 2 * secondaryZeta s := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [secondaryZetaReg_def, secondaryZeta_def]; field_simp [hsub, hpi]; ring

/-- `secondaryZetaReg` coincides everywhere with updating `s ↦ (s - 1) ^ 2 * secondaryZeta s` at
`s = 1` to `1 / (2 * π)`. -/
theorem secondaryZetaReg_eq_update :
    secondaryZetaReg =
      Function.update (fun s : ℂ ↦ (s - 1) ^ 2 * secondaryZeta s) 1 (1 / (2 * (Real.pi : ℂ))) := by
  ext s; rcases eq_or_ne s 1 with rfl | hs
  · simp [secondaryZetaReg_one]
  · rw [Function.update_of_ne hs, secondaryZetaReg_eq_mul_of_ne_one hs]

/-- Holomorphicity of `secondaryZetaReg` on `{s : ℂ | 0 < s.re}`. -/
theorem differentiableOn_secondaryZetaReg :
    DifferentiableOn ℂ secondaryZetaReg {s : ℂ | 0 < s.re} := by
  rw [funext secondaryZetaReg_def]
  have hd_sub : DifferentiableOn ℂ (fun s : ℂ ↦ s - 1) {s : ℂ | 0 < s.re} :=
    differentiableOn_id.sub (differentiableOn_const 1)
  exact ((differentiableOn_const _).sub ((differentiableOn_const _).mul hd_sub)).add
    ((hd_sub.pow 2).mul ((differentiableOn_const _).add
      (differentiableOn_id.mul differentiableOn_secondaryZeta_integral)))

/-- Holomorphicity of `(s - 1) ^ 2 * secondaryZeta s` updated by `1 / (2 * π)` at `s = 1` across
`{s : ℂ | 0 < s.re}`. -/
theorem differentiableOn_update_sub_one_sq_mul_secondaryZeta :
    DifferentiableOn ℂ
      (Function.update (fun s : ℂ ↦ (s - 1) ^ 2 * secondaryZeta s) 1 (1 / (2 * (Real.pi : ℂ))))
      {s : ℂ | 0 < s.re} :=
  secondaryZetaReg_eq_update ▸ differentiableOn_secondaryZetaReg

/-- Holomorphicity of `s ↦ (s - 1) ^ 2 * secondaryZeta s` on `{s : ℂ | 0 < s.re ∧ s ≠ 1}`. -/
theorem differentiableOn_sub_one_sq_mul_secondaryZeta :
    DifferentiableOn ℂ (fun s : ℂ ↦ (s - 1) ^ 2 * secondaryZeta s)
      {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
  ((differentiableOn_id.sub (differentiableOn_const 1)).pow 2).mul differentiableOn_secondaryZeta

/-- Punctured limit `(s - 1) ^ 2 * secondaryZeta s → 1 / (2 * π)` as `s → 1` (`s ≠ 1`). -/
theorem tendsto_sub_one_sq_mul_secondaryZeta_nhds_ne_one :
    Tendsto (fun s : ℂ ↦ (s - 1) ^ 2 * secondaryZeta s) (𝓝[≠] 1)
      (𝓝 (1 / (2 * (Real.pi : ℂ)))) := by
  have hcont : ContinuousAt secondaryZetaReg 1 :=
    (differentiableOn_secondaryZetaReg.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp : (0 : ℝ) < (1 : ℂ).re))).continuousAt
  rw [← secondaryZetaReg_one]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun _ hs ↦
      secondaryZetaReg_eq_mul_of_ne_one hs)

/-- Integrated-by-parts representation of `secondaryZeta s` on `0 < s.re` in terms of
$\int_1^u (S(v) + f(v))\,dv$. -/
theorem secondaryZeta_eq_ibp {s : ℂ} (hs : 0 < s.re) :
    secondaryZeta s =
      1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
        (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1)) + secondaryZetaConst +
        s * (s + 1) * ∫ u in Set.Ioi (1 : ℝ),
          ((∫ v in (1 : ℝ)..u, rvmRemainder v : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  let H : ℝ × ℝ → ℂ := fun p ↦
    if p.2 ≤ p.1 then (rvmRemainder p.2 : ℂ) * ((s + 1) * (p.1 : ℂ) ^ (-s - 2)) else 0
  have hH_meas : AEStronglyMeasurable H (μ.prod μ) := by
    have hm1 : Measurable fun p : ℝ × ℝ ↦ (rvmRemainder p.2 : ℂ) :=
      Complex.continuous_ofReal.measurable.comp (measurable_rvmRemainder.comp measurable_snd)
    have hm2 : AEStronglyMeasurable (fun u : ℝ ↦ (s + 1) * (u : ℂ) ^ (-s - 2)) μ :=
      ContinuousOn.aestronglyMeasurable (fun u hu ↦
        (continuousAt_const.mul
          (hasDerivAt_ofReal_cpow_of_pos (zero_lt_one.trans hu) _).continuousAt).continuousWithinAt)
        measurableSet_Ioi
    have hH_eq : H = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator
        (fun p ↦ (rvmRemainder p.2 : ℂ) * ((s + 1) * (p.1 : ℂ) ^ (-s - 2))) := by
      ext p; by_cases hp : p.2 ≤ p.1 <;> simp [H, hp]
    rw [hH_eq]
    exact (hm1.aestronglyMeasurable.mul (hm2.comp_fst (ν := μ))).indicator
      (measurableSet_le measurable_snd measurable_fst)
  have h_u_int : ∀ v : ℝ, 1 < v → Integrable (fun u : ℝ ↦ H (u, v)) μ ∧
      (∫ u, H (u, v) ∂μ) = (rvmRemainder v : ℂ) * (v : ℂ) ^ (-s - 1) ∧
      (∫ u, ‖H (u, v)‖ ∂μ) = |rvmRemainder v| * ‖s + 1‖ * (v ^ (-s.re - 1) / (s.re + 1)) :=
    fun v hv ↦ by
      have hv0 : 0 < v := zero_lt_one.trans hv
      have hind : (fun u : ℝ ↦ H (u, v)) =ᶠ[ae μ] (Set.Ici v).indicator
          (fun u : ℝ ↦ (rvmRemainder v : ℂ) * ((s + 1) * (u : ℂ) ^ (-s - 2))) :=
        Eventually.of_forall fun u ↦ by dsimp [H]; split_ifs with h <;> simp [Set.mem_Ici, h]
      have hrest : μ.restrict (Set.Ici v) = volume.restrict (Set.Ioi v) := by
        rw [Measure.restrict_restrict measurableSet_Ici,
          show Set.Ici v ∩ Set.Ioi (1 : ℝ) = Set.Ici v from
            Set.inter_eq_left.mpr fun x hx ↦ hv.trans_le hx]
        exact Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
      have hc_int : IntegrableOn (fun u : ℝ ↦ (s + 1) * (u : ℂ) ^ (-s - 2)) (Set.Ioi v) volume :=
        (integrableOn_Ioi_cpow_of_lt (by simp; linarith) hv0).const_mul (s + 1)
      have h_iv : Integrable (fun u : ℝ ↦ H (u, v)) μ := by
        rw [integrable_congr hind, integrable_indicator_iff measurableSet_Ici]
        change Integrable _ (μ.restrict (Set.Ici v))
        rw [hrest]; exact hc_int.const_mul (rvmRemainder v : ℂ)
      have hc_eq : ∫ u in Set.Ioi v, (s + 1) * (u : ℂ) ^ (-s - 2) = (v : ℂ) ^ (-s - 1) := by
        have hd : ∀ u ∈ Set.Ici v,
            HasDerivAt (fun y : ℝ ↦ -(y : ℂ) ^ (-s - 1)) ((s + 1) * (u : ℂ) ^ (-s - 2)) u :=
          fun u hu ↦ (hasDerivAt_ofReal_cpow_of_pos (hv0.trans_le hu) (-s - 1)).neg.congr_deriv
            (by rw [show -s - 1 - 1 = -s - 2 by ring]; ring)
        have ht : Tendsto (fun y : ℝ ↦ -(y : ℂ) ^ (-s - 1)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (tendsto_rpow_neg_atTop (by linarith : 0 < s.re + 1))
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
          rw [norm_neg, norm_cpow_eq_rpow_re_of_pos (by linarith),
            show (-s - 1).re = -(s.re + 1) by simp; ring]
        rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hc_int ht]; ring
      have hn_ind : (fun u : ℝ ↦ ‖H (u, v)‖) =ᶠ[ae μ]
          (Set.Ici v).indicator (fun u : ℝ ↦ |rvmRemainder v| * ‖s + 1‖ * u ^ (-s.re - 2)) :=
        Eventually.of_forall fun u ↦ by
          dsimp [H]; split_ifs with h
          · rw [Set.indicator_of_mem h, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              norm_cpow_eq_rpow_re_of_pos (hv0.trans_le h), show (-s - 2).re = -s.re - 2 by simp,
              mul_assoc]
          · simp [h]
      refine ⟨h_iv, by rw [integral_congr_ae hind, integral_indicator measurableSet_Ici, hrest,
          integral_const_mul, hc_eq], ?_⟩
      rw [integral_congr_ae hn_ind, integral_indicator measurableSet_Ici, hrest,
        integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hv0,
        show -s.re - 2 + 1 = -s.re - 1 by ring]
      congr 1; field_simp [show -s.re - 1 ≠ 0 by linarith, show s.re + 1 ≠ 0 by linarith]; ring
  have hH_int : Integrable H (μ.prod μ) := by
    rw [integrable_prod_iff' hH_meas]
    refine ⟨?_, ((integrableOn_rvmRemainder_cpow hs le_rfl).norm.mul_const
      (‖s + 1‖ / (s.re + 1))).congr ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv using (h_u_int v hv).1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      rw [(h_u_int v hv).2.2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hv), show (-s - 1).re = -s.re - 1 by simp]
      ring
  have hswap : (∫ u, ∫ v, H (u, v) ∂μ ∂μ) = ∫ v, ∫ u, H (u, v) ∂μ ∂μ :=
    (integral_prod H hH_int).symm.trans (integral_prod_symm H hH_int)
  have hrhs : (∫ v, ∫ u, H (u, v) ∂μ ∂μ) =
      ∫ v in Set.Ioi (1 : ℝ), (rvmRemainder v : ℂ) * (v : ℂ) ^ (-s - 1) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv using (h_u_int v hv).2.1
  have hlhs : (∫ u, ∫ v, H (u, v) ∂μ ∂μ) = (s + 1) * ∫ u in Set.Ioi (1 : ℝ),
      ((∫ v in (1 : ℝ)..u, rvmRemainder v : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hind : (fun v : ℝ ↦ H (u, v)) = (Set.Iic u).indicator
        (fun v : ℝ ↦ (rvmRemainder v : ℂ) * ((s + 1) * (u : ℂ) ^ (-s - 2))) := by
      ext v; dsimp [H]; split_ifs with h <;> simp [h]
    rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.Iic_inter_Ioi, integral_mul_const, ← intervalIntegral.integral_of_le hu.out.le,
      intervalIntegral.integral_ofReal]
    ring
  rw [secondaryZeta_def, ← hrhs, ← hswap, hlhs]; ring

/-- Polynomial upper bound `‖secondaryZetaReg s‖ ≤ C * (1 + ‖s‖ ^ 3)` uniformly across
`1 / 2 ≤ s.re`. -/
theorem exists_norm_secondaryZetaReg_le_of_half_le_re :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → ‖secondaryZetaReg s‖ ≤ C * (1 + ‖s‖ ^ 3) := by
  refine ⟨600, by norm_num, fun s hs ↦ ?_⟩
  have hs0 : 0 < s.re := by linarith
  have hint_le : ‖∫ u in Set.Ioi (1 : ℝ), (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ 64 := by
    have h := norm_integral_rvmRemainder_cpow_le hs0 le_rfl
    rw [Real.one_rpow, Real.log_one, mul_zero, zero_div, zero_add, one_mul] at h
    have h1 : 5 / s.re ^ 2 ≤ 20 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : 22 / s.re ≤ 44 := by rw [div_le_iff₀ hs0]; linarith
    linarith
  have hc_le : ‖secondaryZetaConst‖ ≤ 2 := by
    rw [secondaryZetaConst_def, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hnn : 0 ≤ (Real.log (2 * Real.pi) + 1) / (2 * Real.pi) :=
      div_nonneg (by linarith [Real.log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi)])
        (by positivity)
    have hub : (Real.log (2 * Real.pi) + 1) / (2 * Real.pi) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [log_two_pi_le_two, Real.pi_gt_three])
    exact ⟨by linarith, by linarith⟩
  have h1_le : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    exact (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
  have h2_le : ‖(Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ))‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three])), norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact (div_le_one (by positivity)).mpr (by linarith [log_two_pi_le_two, Real.pi_gt_three])
  set r : ℝ := ‖s‖; have hr0 : 0 ≤ r := norm_nonneg s
  have hsm1 : ‖s - 1‖ ≤ r + 1 := by simpa [r] using norm_sub_le s 1
  have hreg : ‖secondaryZetaReg s‖ ≤ 1 + (r + 1) + (r + 1) ^ 2 * (2 + 64 * r) := by
    rw [secondaryZetaReg_def]
    set p1 := (1 : ℂ) / (2 * (Real.pi : ℂ))
    set p2 := ((Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ))) * (s - 1)
    set p3 := secondaryZetaConst +
      s * ∫ u in Set.Ioi (1 : ℝ), (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1)
    have hc : ‖p2‖ ≤ r + 1 := by
      dsimp [p2]; rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h2_le).trans hsm1
    have hd : ‖(s - 1) ^ 2 * p3‖ ≤ (r + 1) ^ 2 * (2 + 64 * r) := by
      rw [norm_mul, norm_pow]; refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsm1 2)
        ((norm_add_le _ _).trans (add_le_add hc_le ?_)) (norm_nonneg _) (by positivity)
      rw [norm_mul, mul_comm 64 r]; exact mul_le_mul_of_nonneg_left hint_le hr0
    linarith [norm_add_le (p1 - p2) ((s - 1) ^ 2 * p3), norm_sub_le p1 p2]
  rcases le_total r 1 with hr1 | hr1 <;> nlinarith [pow_nonneg hr0 3]

private lemma secondaryZetaSeries_ofReal_eq (c : ℝ) :
    secondaryZetaSeries (c : ℂ) = ((∑' k : ℕ, (zetaZeroPosOrd k) ^ (-c) : ℝ) : ℂ) := by
  rw [secondaryZetaSeries_def, ofReal_tsum]; exact tsum_congr fun k ↦ by
    rw [← ofReal_neg, ofReal_cpow (zetaZeroPosOrd_pos k).le]

/-- On `s = c + t * I` with `1 < c`, `‖secondaryZeta (c + t * I)‖ ≤ (secondaryZetaSeries c).re`. -/
theorem norm_secondaryZeta_le_of_one_lt_re {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ‖secondaryZeta ((c : ℂ) + (t : ℂ) * I)‖ ≤ (secondaryZetaSeries (c : ℂ)).re := by
  set s : ℂ := (c : ℂ) + (t : ℂ) * I; have hs : 1 < s.re := by simp [s, hc]
  rw [secondaryZeta_eq_secondaryZetaSeries hs, secondaryZetaSeries_def,
    secondaryZetaSeries_ofReal_eq c, ofReal_re]
  exact (norm_tsum_le_tsum_norm (summable_zetaZeroPosOrd_cpow hs).norm).trans_eq (tsum_congr
    fun k ↦ by
      rw [norm_cpow_eq_rpow_re_of_pos (zetaZeroPosOrd_pos k), show (-s).re = -c by simp [s] ])

/-- Uniform `C / (c - 1) ^ 2` bound on the real Dirichlet series `∑' k, (zetaZeroPosOrd k) ^ (-c)`
across `1 < c ≤ 3`. -/
theorem exists_tsum_zetaZeroPosOrd_rpow_neg_le :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 1 < c → c ≤ 3 →
      (∑' k : ℕ, (zetaZeroPosOrd k) ^ (-c)) ≤ C / (c - 1) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_secondaryZetaReg_le_of_half_le_re
  refine ⟨28 * C₀, by positivity, fun c hc1 hc3 ↦ ?_⟩
  have hsum_nn : 0 ≤ ∑' k : ℕ, (zetaZeroPosOrd k) ^ (-c) :=
    tsum_nonneg fun k ↦ Real.rpow_nonneg (zetaZeroPosOrd_pos k).le _
  have hreg := hC₀ (c : ℂ) (by simp; linarith)
  rw [secondaryZetaReg_eq_mul_of_ne_one (ofReal_ne_one.mpr hc1.ne'),
    secondaryZeta_eq_secondaryZetaSeries (by simp [hc1]), secondaryZetaSeries_ofReal_eq c,
    norm_mul, norm_pow, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hc1), Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsum_nn,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hc1)] at hreg
  have hc_cube : c ^ 3 ≤ 27 := (pow_le_pow_left₀ (by linarith) hc3 3).trans_eq (by norm_num)
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr hc1) 2), mul_comm]
  exact hreg.trans (by nlinarith)

/-- Uniform `C / (c - 1) ^ 2` bound on `‖secondaryZeta (c + t * I)‖` across `1 < c ≤ 3` and
`t ∈ ℝ`. -/
theorem exists_norm_secondaryZeta_le_inv_sub_one_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 1 < c → c ≤ 3 → ∀ t : ℝ,
      ‖secondaryZeta ((c : ℂ) + (t : ℂ) * I)‖ ≤ C / (c - 1) ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_tsum_zetaZeroPosOrd_rpow_neg_le
  refine ⟨C, hC_pos, fun c hc1 hc3 t ↦ (norm_secondaryZeta_le_of_one_lt_re hc1 t).trans ?_⟩
  rw [secondaryZetaSeries_ofReal_eq c, ofReal_re]; exact hC c hc1 hc3

/-! ### 3. Truncated Remainder Bound at $X = t^2$ and Unconditional Strip Bounds -/

/-- For `2 ≤ |t|`, the cutoff remainder $R_{t^2}(1/2 + it)$ is bounded by $C \log |t|$. -/
theorem exists_norm_secondaryZetaCutoffRem_half_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ |t| →
      ‖secondaryZetaCutoffRem (t ^ 2) ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.log |t| := by
  refine ⟨400, by norm_num, fun t ht ↦ ?_⟩
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; norm_num [s] at this
  have ht0 : 0 < |t| := by linarith
  have hlogt : (1 / 2 : ℝ) ≤ Real.log |t| := half_le_log_two.trans (Real.log_le_log two_pos ht)
  have hlogX : Real.log (t ^ 2) = 2 * Real.log |t| := by
    rw [← sq_abs, ← Real.rpow_natCast, Real.log_rpow ht0]; norm_num
  have hp1 : (t ^ 2) ^ (1 - s.re) = |t| := by
    rw [hs_re, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← sq_abs, ← Real.rpow_two,
      ← Real.rpow_mul ht0.le]; norm_num
  have hp2 : (t ^ 2) ^ (-s.re) = |t|⁻¹ := by
    rw [hs_re, ← sq_abs, ← Real.rpow_two, ← Real.rpow_mul ht0.le,
      show (2 : ℝ) * -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
  have hsm1 : |t| ≤ ‖s - 1‖ := by simpa [s] using Complex.abs_im_le_norm (s - 1)
  have hsub0 : 0 < ‖s - 1‖ := lt_of_lt_of_le ht0 hsm1
  have hns : ‖s‖ ≤ 2 * |t| := (norm_add_le (1 / 2 : ℂ) ((t : ℂ) * I)).trans (by simp; linarith)
  have hmain := norm_secondaryZetaCutoffRem_le (X := t ^ 2) (by nlinarith [sq_abs t])
    (by linarith) hs1
  rw [hp1, hp2, hlogX, hs_re] at hmain
  have hb1 : |t| * ((2 * Real.log |t| + 2) / (2 * Real.pi * ‖s - 1‖) +
      1 / (2 * Real.pi * ‖s - 1‖ ^ 2)) ≤ 8 * Real.log |t| := by
    have ha : |t| * ((2 * Real.log |t| + 2) / (2 * Real.pi * ‖s - 1‖)) ≤ 2 * Real.log |t| + 2 := by
      rw [mul_div_assoc']; exact (div_le_div_of_nonneg_left (by positivity) ht0
        (by nlinarith [Real.pi_gt_three])).trans_eq (by field_simp [ht0.ne'])
    have hb : |t| * (1 / (2 * Real.pi * ‖s - 1‖ ^ 2)) ≤ 1 := by
      rw [mul_one_div]; exact (div_le_one (by positivity)).mpr
        (by nlinarith [Real.pi_gt_three, mul_le_mul hsm1 hsm1 ht0.le (norm_nonneg _)])
    linarith
  have hb2 : |t|⁻¹ * ((5 * (2 * Real.log |t|) + 22) +
      ‖s‖ * (5 * (2 * Real.log |t|) / (1 / 2) + 5 / (1 / 2) ^ 2 + 22 / (1 / 2))) ≤
      392 * Real.log |t| := by
    have h1 : |t|⁻¹ * (5 * (2 * Real.log |t|) + 22) ≤ 10 * Real.log |t| + 22 :=
      (mul_le_of_le_one_left (by positivity)
        (inv_le_one_of_one_le₀ (by linarith : 1 ≤ |t|))).trans_eq (by ring)
    have hprod : |t|⁻¹ * ‖s‖ ≤ 2 :=
      (mul_le_mul_of_nonneg_left hns (by positivity)).trans_eq (by field_simp [ht0.ne'])
    have h2 : |t|⁻¹ * (‖s‖ * (5 * (2 * Real.log |t|) / (1 / 2) + 5 / (1 / 2) ^ 2 +
        22 / (1 / 2))) ≤ 2 * (20 * Real.log |t| + 64) := by
      rw [show 5 * (2 * Real.log |t|) / (1 / 2) + 5 / (1 / 2 : ℝ) ^ 2 + 22 / (1 / 2) =
        20 * Real.log |t| + 64 by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hprod (by positivity)
    linarith
  linarith

private lemma secondaryZetaCutoffSum_eq_expSum_add_integral {X : ℝ} (hX : 2 ≤ X) (σ t : ℝ) :
    secondaryZetaCutoffSum X ((σ : ℂ) + (t : ℂ) * I) =
      zetaZeroOrdExpSum X t * ((X ^ (-σ) : ℝ) : ℂ) +
        (σ : ℂ) * ∫ u in (2 : ℝ)..X, zetaZeroOrdExpSum u t * ((u ^ (-σ - 1) : ℝ) : ℂ) := by
  have hw := weighted_cutoff_stieltjes two_pos (by norm_num) hX
    (fun i ↦ (((zetaZeroVal i).im : ℂ)) ^ (-(t : ℂ) * I)) (σ : ℂ)
  have hlhs : (∑ i ∈ (finite_zetaZeroIdx_im_mem_Ioo 0 X).toFinset,
      (((zetaZeroVal i).im : ℂ)) ^ (-(t : ℂ) * I) * (((zetaZeroVal i).im : ℂ)) ^ (-(σ : ℂ))) =
      secondaryZetaCutoffSum X ((σ : ℂ) + (t : ℂ) * I) := by
    rw [secondaryZetaCutoffSum_def]; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr
        ((finite_zetaZeroIdx_im_mem_Ioo 0 X).mem_toFinset.mp hi).1.ne')]; congr 1; ring
  rw [hlhs, ← zetaZeroOrdExpSum_def, ← ofReal_neg, ← ofReal_cpow (by linarith : 0 ≤ X)] at hw
  rw [hw]; congr 2; refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le hX] at hu
  rw [← zetaZeroOrdExpSum_def, ofReal_cpow (by linarith [hu.1] : 0 ≤ u)]; push_cast; rfl

/-- Short-interval upper bound on `zetaZeroCount w - zetaZeroCount u` for `1 ≤ u ≤ w` and
`2 ≤ w`, deduced from the Riemann–von Mangoldt formula. -/
theorem zetaZeroCount_sub_le_of_le {u w : ℝ} (hu1 : 1 ≤ u) (huw : u ≤ w) (hw2 : 2 ≤ w) :
    ((zetaZeroCount w - zetaZeroCount u : ℕ) : ℝ) ≤ 105 * (w - u + 1) * Real.log w := by
  rw [Nat.cast_sub (zetaZeroCount_mono huw)]
  have hlogw : (1 / 2 : ℝ) ≤ Real.log w := half_le_log_two.trans (Real.log_le_log two_pos hw2)
  have hpos : Set.uIcc u w ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le huw]; exact fun _ hy ↦ lt_of_lt_of_le zero_lt_one (hu1.trans hy.1)
  have hcont : ContinuousOn (fun y : ℝ ↦ (1 / (2 * Real.pi)) * Real.log (y / (2 * Real.pi)))
      (Set.uIcc u w) := fun y hy ↦
    (continuousAt_const.mul (hasDerivAt_log_div_two_pi (hpos hy)).continuousAt).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy ↦ hasDerivAt_riemannVonMangoldtMain (hpos hy)) hcont.intervalIntegrable
  have hin := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := w)
    (f := fun y : ℝ ↦ (1 / (2 * Real.pi)) * Real.log (y / (2 * Real.pi)))
    (C := 5 * Real.log w) fun y hy ↦ by
      rw [Set.uIoc_of_le huw] at hy; have hy1 : 1 ≤ y := hu1.trans hy.1.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        ((div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three]))).trans
        ((abs_log_div_two_pi_le hy1).trans (by linarith [Real.log_le_log (by linarith) hy.2]))
  rw [hftc, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huw)] at hin
  have hM : riemannVonMangoldtMain w - riemannVonMangoldtMain u ≤ 5 * (w - u) * Real.log w := by
    linarith [le_abs_self (riemannVonMangoldtMain w - riemannVonMangoldtMain u)]
  have hR : rvmRemainder w - rvmRemainder u ≤ 98 * Real.log w := by
    linarith [(abs_le.mp (abs_rvmRemainder_le_of_one_le (hu1.trans huw))).2,
      (abs_le.mp (abs_rvmRemainder_le_of_one_le hu1)).1, Real.log_le_log (by linarith) huw]
  rw [show (zetaZeroCount w : ℝ) - (zetaZeroCount u : ℝ) =
    (riemannVonMangoldtMain w - riemannVonMangoldtMain u) + (rvmRemainder w - rvmRemainder u) by
      rw [rvmRemainder_def, rvmRemainder_def]; ring]
  nlinarith [sub_nonneg.mpr huw]

private lemma norm_secondaryZetaCutoffSum_le_real (X σ t : ℝ) :
    ‖secondaryZetaCutoffSum X ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      ‖secondaryZetaCutoffSum X (σ : ℂ)‖ := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hreal : secondaryZetaCutoffSum X (σ : ℂ) =
      ((∑ i ∈ (finite_zetaZeroIdx_im_mem_Ioo 0 X).toFinset,
        ((zetaZeroVal i).im) ^ (-σ) : ℝ) : ℂ) := by
    rw [secondaryZetaCutoffSum_def, ofReal_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [← ofReal_neg, ofReal_cpow ((finite_zetaZeroIdx_im_mem_Ioo 0 X).mem_toFinset.mp hi).1.le]
  rw [secondaryZetaCutoffSum_def, hreal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg
      ((finite_zetaZeroIdx_im_mem_Ioo 0 X).mem_toFinset.mp hi).1.le _)]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [norm_cpow_eq_rpow_re_of_pos ((finite_zetaZeroIdx_im_mem_Ioo 0 X).mem_toFinset.mp hi).1,
    show (-s).re = -σ by simp [s] ]

private lemma norm_secondaryZetaCutoffRem_abs_im_le {σ₀ σ t : ℝ} (hσ₀ : 0 < σ₀) (hlo : σ₀ ≤ σ)
    (hhi : σ ≤ 1) (ht : 2 ≤ |t|) :
    ‖secondaryZetaCutoffRem |t| ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (66 + 2 * (5 / σ₀ + 10 / σ₀ ^ 2 + 44 / σ₀)) * |t| ^ (1 - σ) * Real.log |t| := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hσ_pos : 0 < σ := hσ₀.trans_le hlo; have hs_re : s.re = σ := by simp [s]
  have ht0 : 0 < |t| := by linarith
  have hs1 : s ≠ 1 := fun h ↦ (abs_pos.mp ht0) (by simpa [s] using congrArg Complex.im h)
  have hlogt : (1 / 2 : ℝ) ≤ Real.log |t| := half_le_log_two.trans (Real.log_le_log two_pos ht)
  have hmain := norm_secondaryZetaCutoffRem_le (X := |t|) (by linarith) (by linarith) hs1
  rw [hs_re] at hmain
  have hsm1 : |t| ≤ ‖s - 1‖ := by simpa [s] using Complex.abs_im_le_norm (s - 1)
  have hsub0 : 0 < ‖s - 1‖ := lt_of_lt_of_le ht0 hsm1
  have hns : ‖s‖ ≤ 2 * |t| :=
    (norm_add_le (σ : ℂ) ((t : ℂ) * I)).trans (by simp [abs_of_pos hσ_pos]; linarith)
  have hp1 : |t| ^ (1 - σ) * ((Real.log |t| + 2) / (2 * Real.pi * ‖s - 1‖) +
      1 / (2 * Real.pi * ‖s - 1‖ ^ 2)) ≤ 12 * |t| ^ (1 - σ) * Real.log |t| := by
    have ha : (Real.log |t| + 2) / (2 * Real.pi * ‖s - 1‖) ≤ 5 * Real.log |t| :=
      (div_le_self (by linarith) (by nlinarith [Real.pi_gt_three])).trans (by linarith)
    have hb : 1 / (2 * Real.pi * ‖s - 1‖ ^ 2) ≤ 2 * Real.log |t| :=
      ((div_le_one (by positivity)).mpr
        (by nlinarith [Real.pi_gt_three, mul_le_mul hsm1 hsm1 ht0.le (norm_nonneg _)])).trans
        (by linarith)
    nlinarith [Real.rpow_pos_of_pos ht0 (1 - σ)]
  have hbr : 5 * Real.log |t| / σ + 5 / σ ^ 2 + 22 / σ ≤
      (5 / σ₀ + 10 / σ₀ ^ 2 + 44 / σ₀) * Real.log |t| := by
    have d1 : 5 * Real.log |t| / σ ≤ (5 / σ₀) * Real.log |t| := by
      rw [mul_comm 5, mul_div_assoc, mul_comm _ (Real.log |t|)]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hσ₀ hlo)
        (by linarith)
    have h12 : 1 ≤ 2 * Real.log |t| := by linarith
    have d2 : 5 / σ ^ 2 ≤ (10 / σ₀ ^ 2) * Real.log |t| :=
      ((div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hσ₀.le hlo 2)).trans
        (le_mul_of_one_le_right (by positivity) h12)).trans_eq (by ring)
    have d3 : 22 / σ ≤ (44 / σ₀) * Real.log |t| :=
      ((div_le_div_of_nonneg_left (by norm_num) hσ₀ hlo).trans
        (le_mul_of_one_le_right (by positivity) h12)).trans_eq (by ring)
    linarith
  have hc1 : |t| ^ (-σ) * (5 * Real.log |t| + 22) ≤ 54 * |t| ^ (1 - σ) * Real.log |t| :=
    (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : -σ ≤ 1 - σ))
      (by linarith : 5 * Real.log |t| + 22 ≤ 54 * Real.log |t|)
      (by positivity) (by positivity)).trans_eq (by ring)
  have hc2 : |t| ^ (-σ) * (‖s‖ * (5 * Real.log |t| / σ + 5 / σ ^ 2 + 22 / σ)) ≤
      (2 * (5 / σ₀ + 10 / σ₀ ^ 2 + 44 / σ₀)) * |t| ^ (1 - σ) * Real.log |t| :=
    (mul_le_mul_of_nonneg_left (mul_le_mul hns hbr (by positivity) (by positivity))
      (by positivity)).trans_eq (by
        rw [show |t| ^ (-σ) * (2 * |t| * ((5 / σ₀ + 10 / σ₀ ^ 2 + 44 / σ₀) * Real.log |t|)) =
          (2 * (5 / σ₀ + 10 / σ₀ ^ 2 + 44 / σ₀)) * (|t| ^ (-σ) * |t| ^ (1 : ℝ)) *
            Real.log |t| by rw [Real.rpow_one]; ring, ← Real.rpow_add ht0,
          show -σ + (1 : ℝ) = 1 - σ by ring])
  linarith

private lemma zetaZeroCount_le_mul_log {u : ℝ} (hu : 2 ≤ u) :
    (zetaZeroCount u : ℝ) ≤ 105 * u * Real.log u := by
  have h := zetaZeroCount_sub_le_of_le le_rfl (by linarith : 1 ≤ u) hu
  simpa [zetaZeroCount_eq_zero_of_le_fourteen (by norm_num : (1 : ℝ) ≤ 14)] using h

private lemma norm_secondaryZetaCutoffSum_abs_im_le_add {σ t : ℝ} (hσ : 0 < σ) (ht : 2 ≤ |t|) :
    ‖secondaryZetaCutoffSum |t| ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      105 * |t| ^ (1 - σ) * Real.log |t| +
        σ * ‖∫ u in (2 : ℝ)..|t|, (zetaZeroCount u : ℂ) * ((u ^ (-σ - 1) : ℝ) : ℂ)‖ := by
  have ht0 : 0 < |t| := by linarith
  have htri := norm_secondaryZetaCutoffSum_le_real |t| σ t
  have h0eq := secondaryZetaCutoffSum_eq_expSum_add_integral ht σ 0
  simp only [ofReal_zero, zero_mul, add_zero, zetaZeroOrdExpSum_zero_right] at h0eq
  rw [h0eq] at htri
  have hb1 : ‖(zetaZeroCount |t| : ℂ) * ((|t| ^ (-σ) : ℝ) : ℂ)‖ ≤
      105 * |t| ^ (1 - σ) * Real.log |t| := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    exact (mul_le_mul_of_nonneg_right (zetaZeroCount_le_mul_log ht) (by positivity)).trans_eq
      (by rw [show 105 * |t| * Real.log |t| * |t| ^ (-σ) =
            105 * (|t| ^ (1 : ℝ) * |t| ^ (-σ)) * Real.log |t| by rw [Real.rpow_one]; ring,
          ← Real.rpow_add ht0, show (1 : ℝ) + -σ = 1 - σ by ring])
  refine htri.trans ((norm_add_le _ _).trans (add_le_add hb1 ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ]

/-- Unconditional Ivić vertical growth bound `‖secondaryZeta (σ + t * I)‖ ≤ C * |t| ^ (1 - σ) *
log |t|` uniformly across every compact strip `σ₀ ≤ σ ≤ σ₁` inside `(0, 1)` for `2 ≤ |t|`. -/
theorem exists_norm_secondaryZeta_strip_le {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : σ₁ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, σ₀ ≤ σ → σ ≤ σ₁ → 2 ≤ |t| →
      ‖secondaryZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * |t| ^ (1 - σ) * Real.log |t| := by
  set K_rem : ℝ := 66 + 2 * (5 / σ₀ + 10 / σ₀ ^ 2 + 44 / σ₀)
  set K_sum : ℝ := 105 + 105 / (1 - σ₁)
  refine ⟨K_sum + K_rem + 1, by positivity, fun σ t hlo hhi ht ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hσ_pos : 0 < σ := hσ₀.trans_le hlo; have h1mσ_pos : 0 < 1 - σ := by linarith
  have ht0 : 0 < |t| := by linarith
  have hs1 : s ≠ 1 := fun h ↦ (abs_pos.mp ht0) (by simpa [s] using congrArg Complex.im h)
  have hlogt : (1 / 2 : ℝ) ≤ Real.log |t| := half_le_log_two.trans (Real.log_le_log two_pos ht)
  rw [secondaryZeta_eq_cutoffSum_add_rem (X := |t|) (by linarith) (by simp [s, hσ_pos]) hs1]
  have hsum_bd : ‖secondaryZetaCutoffSum |t| s‖ ≤ K_sum * |t| ^ (1 - σ) * Real.log |t| := by
    have hint_u : IntervalIntegrable (fun u : ℝ ↦ (105 * Real.log |t|) * u ^ (-σ))
        volume 2 |t| := by
      refine (ContinuousOn.const_mul ?_ _).intervalIntegrable; rw [Set.uIcc_of_le ht]
      exact fun u hu ↦
        (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hu.1]))).continuousWithinAt
    have hin := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun u : ℝ ↦ (zetaZeroCount u : ℂ) * ((u ^ (-σ - 1) : ℝ) : ℂ))
      ht (Eventually.of_forall fun u hu ↦ by
        have hu0 : 0 < u := by linarith [hu.1]
        rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
        exact (mul_le_mul_of_nonneg_right ((zetaZeroCount_le_mul_log hu.1.le).trans
          (mul_le_mul_of_nonneg_left (Real.log_le_log hu0 hu.2) (by positivity)))
          (by positivity)).trans_eq (by
            rw [show 105 * u * Real.log |t| * u ^ (-σ - 1) =
              (105 * Real.log |t|) * (u ^ (1 : ℝ) * u ^ (-σ - 1)) by rw [Real.rpow_one]; ring,
              ← Real.rpow_add hu0, show (1 : ℝ) + (-σ - 1) = -σ by ring])) hint_u
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))] at hin
    have hrpow_int : (|t| ^ (-σ + 1) - (2 : ℝ) ^ (-σ + 1)) / (-σ + 1) ≤
        |t| ^ (1 - σ) / (1 - σ₁) := by
      rw [show -σ + 1 = 1 - σ by ring]
      exact (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) h1mσ_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))
    have hb2 : σ * ‖∫ u in (2 : ℝ)..|t|, (zetaZeroCount u : ℂ) * ((u ^ (-σ - 1) : ℝ) : ℂ)‖ ≤
        (105 / (1 - σ₁)) * |t| ^ (1 - σ) * Real.log |t| :=
      (mul_le_mul (by linarith : σ ≤ 1)
        (hin.trans (mul_le_mul_of_nonneg_left hrpow_int (by positivity)))
        (norm_nonneg _) zero_le_one).trans_eq (by ring)
    exact (norm_secondaryZetaCutoffSum_abs_im_le_add hσ_pos ht).trans (by dsimp [K_sum]; linarith)
  have hrem_bd : ‖secondaryZetaCutoffRem |t| s‖ ≤ K_rem * |t| ^ (1 - σ) * Real.log |t| :=
    norm_secondaryZetaCutoffRem_abs_im_le hσ₀ hlo (by linarith) ht
  exact (norm_add_le _ _).trans (by nlinarith [Real.rpow_pos_of_pos ht0 (1 - σ)])

/-- Uniform upper bound `‖secondaryZeta (σ + t * I)‖ ≤ C * |t| ^ (1 - σ) * (log |t|) ^ 2` across
the closed right strip `σ₀ ≤ σ ≤ 1` (`0 < σ₀`) for `2 ≤ |t|`, remaining uniform up to the boundary
line `σ = 1`. -/
theorem exists_norm_secondaryZeta_closed_right_strip_le {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, σ₀ ≤ σ → σ ≤ 1 → 2 ≤ |t| →
      ‖secondaryZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C * |t| ^ (1 - σ) * (Real.log |t|) ^ 2 := by
  set K_rem : ℝ := 66 + 2 * (5 / σ₀ + 10 / σ₀ ^ 2 + 44 / σ₀)
  refine ⟨315 + 2 * K_rem + 1, by positivity, fun σ t hlo hhi ht ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hσ_pos : 0 < σ := hσ₀.trans_le hlo
  have h1mσ_nn : 0 ≤ 1 - σ := sub_nonneg.mpr hhi
  have ht0 : 0 < |t| := by linarith
  have hs1 : s ≠ 1 := fun h ↦ (abs_pos.mp ht0) (by simpa [s] using congrArg Complex.im h)
  have hlogt : (1 / 2 : ℝ) ≤ Real.log |t| := half_le_log_two.trans (Real.log_le_log two_pos ht)
  have hlog_le_sq : Real.log |t| ≤ 2 * (Real.log |t|) ^ 2 := by nlinarith
  rw [secondaryZeta_eq_cutoffSum_add_rem (X := |t|) (by linarith) (by simp [s, hσ_pos]) hs1]
  have hsum_bd : ‖secondaryZetaCutoffSum |t| s‖ ≤
      315 * |t| ^ (1 - σ) * (Real.log |t|) ^ 2 := by
    have hb1 : 105 * |t| ^ (1 - σ) * Real.log |t| ≤ 210 * |t| ^ (1 - σ) * (Real.log |t|) ^ 2 :=
      (mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)).trans_eq (by ring)
    have hint_u : IntervalIntegrable
        (fun u : ℝ ↦ (105 * |t| ^ (1 - σ) * Real.log |t|) * u⁻¹) volume 2 |t| := by
      refine (ContinuousOn.const_mul ?_ _).intervalIntegrable; rw [Set.uIcc_of_le ht]
      exact continuousOn_inv₀.mono fun u hu ↦ by simp; linarith [hu.1]
    have hin := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun u : ℝ ↦ (zetaZeroCount u : ℂ) * ((u ^ (-σ - 1) : ℝ) : ℂ))
      ht (Eventually.of_forall fun u hu ↦ by
        have hu0 : 0 < u := by linarith [hu.1]
        rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
        calc (zetaZeroCount u : ℝ) * u ^ (-σ - 1)
            ≤ (105 * u * Real.log |t|) * u ^ (-σ - 1) :=
              mul_le_mul_of_nonneg_right ((zetaZeroCount_le_mul_log hu.1.le).trans
                (mul_le_mul_of_nonneg_left (Real.log_le_log hu0 hu.2) (by positivity)))
                (by positivity)
          _ = (105 * Real.log |t|) * (u ^ (1 - σ) * u⁻¹) := by
              rw [show 105 * u * Real.log |t| * u ^ (-σ - 1) =
                (105 * Real.log |t|) * (u ^ (1 : ℝ) * u ^ (-σ - 1)) by rw [Real.rpow_one]; ring,
                ← Real.rpow_add hu0, show (1 : ℝ) + (-σ - 1) = (1 - σ) + (-1 : ℝ) by ring,
                Real.rpow_add hu0, Real.rpow_neg_one]
          _ ≤ (105 * Real.log |t|) * (|t| ^ (1 - σ) * u⁻¹) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu0.le hu.2 h1mσ_nn) (by positivity))
                (by positivity)
          _ = (105 * |t| ^ (1 - σ) * Real.log |t|) * u⁻¹ := by ring) hint_u
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos two_pos ht0] at hin
    have hb2 : σ * ‖∫ u in (2 : ℝ)..|t|, (zetaZeroCount u : ℂ) * ((u ^ (-σ - 1) : ℝ) : ℂ)‖ ≤
        105 * |t| ^ (1 - σ) * (Real.log |t|) ^ 2 :=
      (mul_le_mul hhi (hin.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by linarith : |t| / 2 ≤ |t|)) (by positivity)))
        (norm_nonneg _) zero_le_one).trans_eq (by ring)
    exact (norm_secondaryZetaCutoffSum_abs_im_le_add hσ_pos ht).trans (by linarith)
  have hrem_bd : ‖secondaryZetaCutoffRem |t| s‖ ≤
      2 * K_rem * |t| ^ (1 - σ) * (Real.log |t|) ^ 2 :=
    ((norm_secondaryZetaCutoffRem_abs_im_le hσ₀ hlo hhi ht).trans
      (mul_le_mul_of_nonneg_left hlog_le_sq (by positivity))).trans_eq (by ring)
  exact (norm_add_le _ _).trans
    (by nlinarith [Real.rpow_pos_of_pos ht0 (1 - σ), sq_nonneg (Real.log |t|)])

/-- Unconditional upper bound `‖secondaryZeta (1 + t * I)‖ ≤ C * (log |t|) ^ 2` on the boundary
line `σ = 1` for `2 ≤ |t|`. -/
theorem exists_norm_secondaryZeta_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ |t| →
      ‖secondaryZeta (1 + (t : ℂ) * I)‖ ≤ C * (Real.log |t|) ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_secondaryZeta_closed_right_strip_le zero_lt_one
  exact ⟨C, hC_pos, fun t ht ↦ by simpa using hC 1 t le_rfl le_rfl ht⟩

/-- Vertical-line Ivić bound `‖secondaryZeta (σ + t * I)‖ ≤ C * (|t| ^ (1 - σ) * log |t| +
(log |t|) ^ 2)` for every fixed `σ ∈ (0, 1]` across `2 ≤ |t|`. -/
theorem exists_norm_secondaryZeta_vertical_le {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ |t| →
      ‖secondaryZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C * (|t| ^ (1 - σ) * Real.log |t| + (Real.log |t|) ^ 2) := by
  rcases lt_or_eq_of_le hσ₁ with hlt | rfl
  · obtain ⟨C, hC_pos, hC⟩ := exists_norm_secondaryZeta_strip_le hσ₀ hlt
    exact ⟨C, hC_pos, fun t ht ↦
      (hC σ t le_rfl le_rfl ht).trans (by nlinarith [sq_nonneg (Real.log |t|)])⟩
  · obtain ⟨C, hC_pos, hC⟩ := exists_norm_secondaryZeta_one_le
    refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
    rw [ofReal_one, sub_self, Real.rpow_zero, one_mul]
    exact (hC t ht).trans (by nlinarith [Real.log_nonneg (by linarith : 1 ≤ |t|)])

/-- Unconditional critical-line growth bound `‖secondaryZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (1 / 2) *
log |t|` for `2 ≤ |t|`. -/
theorem exists_norm_secondaryZeta_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ |t| →
      ‖secondaryZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C * |t| ^ (1 / 2 : ℝ) * Real.log |t| := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_secondaryZeta_strip_le (σ₀ := 1 / 2) (σ₁ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  have h := hC (1 / 2) t le_rfl le_rfl ht
  rwa [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h

/-! ### 4. Error-to-Growth Transfer on $\mathrm{Re} s = 1/2$ -/

/-- Quantitative fixed-exponent transfer: an error bound
`‖zetaZeroOrdError x τ‖ ≤ C₁ * |τ| ^ α * x ^ (1 / 2)` for `2 ≤ x ≤ τ ^ 2` (`α ≥ 0`) implies
`‖secondaryZeta (1 / 2 + t * I)‖ ≤ C₂ * |t| ^ α * (1 + log |t|)` for all `1 ≤ |t|`. -/
theorem exists_norm_secondaryZeta_half_le_of_error_bound {α C₁ : ℝ} (hα : 0 ≤ α) (hC₁ : 0 < C₁)
    (herr : ∀ x τ : ℝ, 2 ≤ x → x ≤ τ ^ 2 →
      ‖zetaZeroOrdError x τ‖ ≤ C₁ * |τ| ^ α * x ^ (1 / 2 : ℝ)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ t : ℝ, 1 ≤ |t| →
      ‖secondaryZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C₂ * |t| ^ α * (1 + Real.log |t|) := by
  obtain ⟨C_rem, hC_rem_pos, hC_rem⟩ := exists_norm_secondaryZetaCutoffRem_half_sq_le
  obtain ⟨C_reg, hC_reg_pos, hC_reg⟩ := exists_norm_secondaryZetaReg_le_of_half_le_re
  set C₂ : ℝ := max (68 * C_reg) (C_rem + 30 + 3 * C₁)
  refine ⟨C₂, lt_max_of_lt_left (by positivity), fun t ht1 ↦ ?_⟩
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; norm_num [s] at this
  have ht0 : 0 < |t| := zero_lt_one.trans_le ht1
  have ht_rpow : 1 ≤ |t| ^ α := Real.one_le_rpow ht1 hα
  have hlog_nn : 0 ≤ Real.log |t| := Real.log_nonneg ht1
  by_cases ht2 : 2 ≤ |t|
  · have ht_ne : t ≠ 0 := abs_pos.mp ht0
    have hX2 : 2 ≤ t ^ 2 := by nlinarith [sq_abs t]
    rw [secondaryZeta_eq_cutoffSum_add_rem (X := t ^ 2) (by linarith) (by simp [s]) hs1]
    have hexp_bd : ∀ u : ℝ, 2 ≤ u → u ≤ t ^ 2 →
        ‖zetaZeroOrdExpSum u t‖ ≤
          (14 * Real.log |t| / |t|) * u + 1 + C₁ * |t| ^ α * u ^ (1 / 2 : ℝ) :=
      fun u hu2 hut2 ↦ by
        have hu0 : 0 < u := by linarith
        have hut2' : u ≤ |t| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]; exact hut2
        have hlogu_le : Real.log u ≤ 2 * Real.log |t| := by
          simpa [Real.log_rpow ht0] using Real.log_le_log hu0 hut2'
        have hlog_14 : |Real.log (u / (2 * Real.pi))| + 1 ≤ 14 * Real.log |t| := by
          linarith [abs_log_div_two_pi_le (by linarith : 1 ≤ u),
            half_le_log_two.trans (Real.log_le_log two_pos hu2)]
        have hmain_bd : ‖zetaZeroOrdMainIntegral u t‖ ≤ (14 * Real.log |t| / |t|) * u + 1 := by
          rw [zetaZeroOrdMainIntegral_eq_sub_at_two hu0 t]
          refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_zetaZeroOrdMainTerm_two_le_one t))
          exact (norm_zetaZeroOrdMainTerm_le_div_abs_tau hu0 ht_ne).trans
            ((mul_le_mul (div_le_div_of_nonneg_left hu0.le ht0 (by nlinarith [Real.pi_gt_three]))
              hlog_14 (by positivity) (by positivity)).trans_eq (by ring))
        rw [show zetaZeroOrdExpSum u t = zetaZeroOrdMainIntegral u t + zetaZeroOrdError u t by
          rw [zetaZeroOrdError_def]; ring]
        exact (norm_add_le _ _).trans (add_le_add hmain_bd (herr u t hu2 hut2))
    have hsq_half : (t ^ 2) ^ (1 / 2 : ℝ) = |t| := by
      rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul ht0.le]; norm_num
    have hsq_nhalf : (t ^ 2) ^ (-(1 / 2 : ℝ)) = |t|⁻¹ := by
      rw [Real.rpow_neg (sq_nonneg t), hsq_half]
    have hterm1 : ‖zetaZeroOrdExpSum (t ^ 2) t * (((t ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤
        (15 + C₁) * |t| ^ α * (1 + Real.log |t|) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hsq_nhalf, abs_inv, abs_abs]
      have hb := hexp_bd (t ^ 2) hX2 le_rfl; rw [hsq_half] at hb
      have h1 : ((14 * Real.log |t| / |t|) * t ^ 2 + 1 + C₁ * |t| ^ α * |t|) * |t|⁻¹ =
          14 * Real.log |t| + |t|⁻¹ + C₁ * |t| ^ α := by rw [← sq_abs]; field_simp [ht0.ne']
      exact ((mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq h1).trans
        (by nlinarith [inv_le_one_of_one_le₀ ht1, mul_le_mul_of_nonneg_left ht_rpow hlog_nn])
    have hc_rpow : ∀ p : ℝ, ContinuousOn (fun u : ℝ ↦ u ^ p) (Set.uIcc 2 (t ^ 2)) := fun p ↦ by
      rw [Set.uIcc_of_le hX2]; exact fun u hu ↦
        (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hu.1]))).continuousWithinAt
    have hi1 :=
      ((hc_rpow (-(1 / 2 : ℝ))).const_mul (14 * Real.log |t| / |t|)).intervalIntegrable
        (μ := volume)
    have hi2 := (hc_rpow (-(3 / 2 : ℝ))).intervalIntegrable (μ := volume)
    have hi3 := ((hc_rpow (-1 : ℝ)).const_mul (C₁ * |t| ^ α)).intervalIntegrable (μ := volume)
    have hin := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun u : ℝ ↦ zetaZeroOrdExpSum u t * ((u ^ (-(1 / 2 : ℝ) - 1) : ℝ) : ℂ))
      hX2 (Eventually.of_forall fun u hu ↦ by
        have hu0 : 0 < u := by linarith [hu.1]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu0 _),
          show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
        exact (mul_le_mul_of_nonneg_right (hexp_bd u hu.1.le hu.2) (by positivity)).trans_eq (by
          rw [show ((14 * Real.log |t| / |t|) * u + 1 + C₁ * |t| ^ α * u ^ (1 / 2 : ℝ)) *
              u ^ (-(3 / 2 : ℝ)) =
              (14 * Real.log |t| / |t|) * (u ^ (1 : ℝ) * u ^ (-(3 / 2 : ℝ))) +
              u ^ (-(3 / 2 : ℝ)) + (C₁ * |t| ^ α) * (u ^ (1 / 2 : ℝ) * u ^ (-(3 / 2 : ℝ))) by
            rw [Real.rpow_one]; ring, ← Real.rpow_add hu0, ← Real.rpow_add hu0]; norm_num))
      ((hi1.add hi2).add hi3)
    have hint_val : ∫ u in (2 : ℝ)..(t ^ 2),
        ((14 * Real.log |t| / |t|) * u ^ (-(1 / 2 : ℝ)) + u ^ (-(3 / 2 : ℝ)) +
          (C₁ * |t| ^ α) * u ^ (-1 : ℝ)) ≤
        28 * Real.log |t| + 2 + 2 * C₁ * |t| ^ α * Real.log |t| := by
      have h0_notMem : (0 : ℝ) ∉ Set.uIcc 2 (t ^ 2) := fun h0 ↦ by
        rw [Set.uIcc_of_le hX2] at h0; linarith [h0.1]
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inr ⟨by norm_num, h0_notMem⟩),
        show (fun x : ℝ ↦ x ^ (-1 : ℝ)) = fun x : ℝ ↦ x⁻¹ from funext Real.rpow_neg_one,
        integral_inv_of_pos two_pos (by positivity),
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, hsq_half,
        show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, hsq_nhalf]
      have hv1 : (14 * Real.log |t| / |t|) * ((|t| - (2 : ℝ) ^ (1 / 2 : ℝ)) / (1 / 2)) ≤
          28 * Real.log |t| :=
        (mul_le_mul_of_nonneg_left
          (by linarith [Real.rpow_nonneg zero_le_two (1 / 2 : ℝ)] :
            (|t| - (2 : ℝ) ^ (1 / 2 : ℝ)) / (1 / 2) ≤ 2 * |t|)
          (by positivity)).trans_eq (by field_simp [ht0.ne']; ring)
      have hv2 : (|t|⁻¹ - (2 : ℝ) ^ (-(1 / 2 : ℝ))) / (-(1 / 2 : ℝ)) ≤ 2 := by
        linarith [Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num : -(1 / 2 : ℝ) ≤ 0),
          inv_nonneg.mpr ht0.le]
      have hv3 : (C₁ * |t| ^ α) * Real.log (t ^ 2 / 2) ≤ 2 * C₁ * |t| ^ α * Real.log |t| := by
        have hl : Real.log (t ^ 2 / 2) ≤ 2 * Real.log |t| :=
          (Real.log_le_log (by positivity) (by linarith : t ^ 2 / 2 ≤ t ^ 2)).trans_eq
            (by rw [← sq_abs, ← Real.rpow_natCast, Real.log_rpow ht0]; norm_num)
        exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by ring)
      linarith
    have hterm2 : ‖((1 / 2 : ℝ) : ℂ) * ∫ u in (2 : ℝ)..(t ^ 2),
        zetaZeroOrdExpSum u t * ((u ^ (-(1 / 2 : ℝ) - 1) : ℝ) : ℂ)‖ ≤
        (15 + 2 * C₁) * |t| ^ α * (1 + Real.log |t|) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (mul_le_mul_of_nonneg_left (hin.trans hint_val) (by norm_num)).trans
        (by nlinarith [mul_le_mul_of_nonneg_left ht_rpow hlog_nn])
    have hsum_bd : ‖secondaryZetaCutoffSum (t ^ 2) s‖ ≤
        (30 + 3 * C₁) * |t| ^ α * (1 + Real.log |t|) := by
      rw [show s = (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) by norm_num [s],
        secondaryZetaCutoffSum_eq_expSum_add_integral hX2 (1 / 2) t]
      exact (norm_add_le _ _).trans (by linarith)
    have hrem_bd : ‖secondaryZetaCutoffRem (t ^ 2) s‖ ≤ C_rem * |t| ^ α * (1 + Real.log |t|) :=
      (hC_rem t ht2).trans (by nlinarith [mul_le_mul_of_nonneg_left ht_rpow hlog_nn])
    exact ((norm_add_le _ _).trans (by linarith)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
  · push Not at ht2
    have hsm1 : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1); simp [s] at this; linarith
    have hns : ‖s‖ ≤ 5 / 2 := (norm_add_le (1 / 2 : ℂ) ((t : ℂ) * I)).trans (by simp; linarith)
    have hreg := hC_reg s (by simp [s])
    rw [secondaryZetaReg_eq_mul_of_ne_one hs1, norm_mul, norm_pow] at hreg
    have h68 : ‖secondaryZeta s‖ ≤ 68 * C_reg := by
      have hsq : (1 / 4 : ℝ) ≤ ‖s - 1‖ ^ 2 := by nlinarith
      have hcube : ‖s‖ ^ 3 ≤ (5 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg s) hns 3
      nlinarith [norm_nonneg (secondaryZeta s)]
    exact (h68.trans (le_max_left _ _)).trans
      ((by ring : C₂ = C₂ * 1 * 1) ▸ mul_le_mul
        (mul_le_mul_of_nonneg_left ht_rpow (by positivity))
        (by linarith) zero_le_one (by positivity))

/-- Every-`ε > 0` transfer: if for every `ε > 0` one has
`‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ (A + ε) * x ^ (1 / 2)` on `2 ≤ x ≤ τ ^ 2` (`A ≥ 0`), then for
every `ε > 0` one has `‖secondaryZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (A + ε)` for `1 ≤ |t|`. -/
theorem secondaryZeta_half_bound_of_zetaZeroOrdError_bound {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x → x ≤ τ ^ 2 → ‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ (A + ε) * x ^ (1 / 2 : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      1 ≤ |t| → ‖secondaryZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C * |t| ^ (A + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_norm_secondaryZeta_half_le_of_error_bound (by linarith) hC₁_pos hC₁
  refine ⟨C₂ * (1 + 2 / ε), by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 < |t| := zero_lt_one.trans_le ht
  have hlog : 1 + Real.log |t| ≤ (1 + 2 / ε) * |t| ^ (ε / 2) := by
    have h1 := Real.one_le_rpow ht (half_pos hε).le
    have h2 : Real.log |t| ≤ (2 / ε) * |t| ^ (ε / 2) :=
      (log_le_rpow_div ht (half_pos hε)).trans_eq (by ring)
    linarith
  exact (hC₂ t ht).trans ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq
    (by rw [show C₂ * |t| ^ (A + ε / 2) * ((1 + 2 / ε) * |t| ^ (ε / 2)) =
          C₂ * (1 + 2 / ε) * (|t| ^ (A + ε / 2) * |t| ^ (ε / 2)) by ring, ← Real.rpow_add ht0]
        congr 2; ring))

end Papers.arxiv_2505_14228
