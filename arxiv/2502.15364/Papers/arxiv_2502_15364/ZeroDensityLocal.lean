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

public import Papers.arxiv_2502_15364.MollifierMeanSquare
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroDetection
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Meromorphic.Counting.Jensen

/-!
# Local Zero-Count, Jensen, and Blaschke-Factor Estimates for the Mollified Zeta Function

This module isolates the local complex-analytic estimates needed for Littlewood's rectangle
argument in `ZeroDensity.lean`:

* **Zero symmetry and upper-half-plane reduction**: conjugation invariance of `zetaZeroOrder` and
  comparison `zetaZeroCount_le_const_add_two_mul_upper`.
* **Auxiliary Littlewood function (`littlewoodFn`, `upperStripSet`)**: analyticity, growth bounds,
  and right-half-plane stability for $f_X(s) = 1 - (1 - \zeta(s) M_X(s))^2$.
* **Local Jensen and Borel–Carathéodory bounds (`exists_jensen_and_logDeriv_ball_le`)**: zero
  factorization via `toMeromorphicNFOn`, disc zero-count bounds, and logarithmic-derivative bounds
  on horizontal segments.
* **Blaschke reflection and horizontal-segment estimates (`blaschke_rect_integral_ge`,
  `blaschke_horiz_segment_im_abs_le`)**: lower bounds for the Blaschke kernel on $\mathrm{Re}(s)=2$
  and bucketed tail bounds for horizontal integrals of $\arg F_B$.

## Source correspondence

* `main.tex`, Section 1 (`\eqref{eqn:zerodensity}`, lines 95–99).

## Formalization notes

None.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric RiemannZeta
open scoped Topology Interval ComplexConjugate

namespace Papers.arxiv_2502_15364

/-! ### 1. Zero Symmetry and Reduction to Upper-Strip Zeros -/

/-- The integer zero multiplicity `zetaZeroOrder ρ` equals the analytic order of `riemannZeta₁` at
`ρ`. -/
theorem zetaZeroOrder_eq_analyticOrderNatAt (ρ : ℂ) :
    zetaZeroOrder ρ = analyticOrderNatAt riemannZeta₁ ρ := by
  have h1 : ((zetaZeroOrder ρ : ℤ) : WithTop ℤ) =
      ((analyticOrderNatAt riemannZeta₁ ρ : ℤ) : WithTop ℤ) := by
    rw [← meromorphicOrderAt_riemannZeta₁_eq ρ, (analyticAt_riemannZeta₁ ρ).meromorphicOrderAt_eq]
    dsimp only [analyticOrderNatAt]
    rw [← ENat.natCast_toNat (analyticOrderAt_riemannZeta₁_ne_top ρ)]
    rfl
  exact_mod_cast h1

private lemma analyticAt_conj_conj {g : ℂ → ℂ} {w : ℂ} (hg : AnalyticAt ℂ g (conj w)) :
    AnalyticAt ℂ (fun z : ℂ ↦ conj (g (conj z))) w := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hg.eventually_analyticAt
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_ball w (mem_ball_self hr)
  have hcz : conj z ∈ ball (conj w) r := by simpa [dist_eq_norm, ← map_sub] using mem_ball.mp hz
  refine (hasDerivAt_iff_tendsto (f' := conj (deriv g (conj z))).mpr
    (((hasDerivAt_iff_tendsto.mp (hball (conj z) hcz).differentiableAt.hasDerivAt).comp
      (by simpa using Complex.continuous_conj.tendsto z : Tendsto conj (𝓝 z) (𝓝 (conj z)))).congr
      fun u ↦ ?_)).differentiableAt.differentiableWithinAt
  dsimp only [Function.comp_apply, smul_eq_mul]
  rw [← map_sub (starRingEnd ℂ) u z, Complex.norm_conj,
    ← Complex.norm_conj (conj (g (conj u)) - conj (g (conj z)) -
      (u - z) * conj (deriv g (conj z)))]
  simp only [map_sub, map_mul, Complex.conj_conj]

private lemma zetaZeroOrder_conj (ρ : ℂ) : zetaZeroOrder (conj ρ) = zetaZeroOrder ρ := by
  obtain ⟨g, hg_an, hg0, hev⟩ := ((analyticAt_riemannZeta₁ ρ).analyticOrderAt_eq_natCast).mp
    (by rw [← ENat.natCast_toNat (analyticOrderAt_riemannZeta₁_ne_top ρ)])
  suffices hord : analyticOrderAt riemannZeta₁ (conj ρ) = (zetaZeroOrder ρ : ℕ∞) by
    rw [zetaZeroOrder_eq_analyticOrderNatAt, analyticOrderNatAt, hord, ENat.toNat_natCast]
  refine ((analyticAt_riemannZeta₁ (conj ρ)).analyticOrderAt_eq_natCast).mpr
    ⟨_, analyticAt_conj_conj (by simpa using hg_an), by simpa using hg0, ?_⟩
  filter_upwards [(by simpa using Complex.continuous_conj.tendsto (conj ρ) :
    Tendsto conj (𝓝 (conj ρ)) (𝓝 ρ)) hev] with z hz
  have hord_eq : (analyticOrderAt riemannZeta₁ ρ).toNat = zetaZeroOrder ρ :=
    (zetaZeroOrder_eq_analyticOrderNatAt ρ).symm
  rw [hord_eq] at hz
  rw [← Complex.conj_conj z, ExplicitPrimeAbundancy.riemannZeta₁_conj (conj z),
    hz, smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj, smul_eq_mul]

/-- Bound the symmetric zero count `zetaZeroCount σ T` by the low-height constant
`zetaZeroCount 0 11` plus twice the count of zeros with `11 ≤ ρ.im`. -/
theorem zetaZeroCount_le_const_add_two_mul_upper {σ T : ℝ} (hσ : 0 ≤ σ) :
    (zetaZeroCount σ T : ℝ) ≤ (zetaZeroCount 0 11 : ℝ) +
      2 * ((∑ ρ ∈ (zetaZerosInBox σ T).filter (fun ρ ↦ 11 ≤ ρ.im), zetaZeroOrder ρ : ℕ) : ℝ) := by
  classical
  set Z := zetaZerosInBox σ T
  set Z_pos := Z.filter fun ρ ↦ 11 ≤ ρ.im; set Z_neg := Z.filter fun ρ ↦ ρ.im ≤ -11
  have hlo : ∑ ρ ∈ Z.filter (fun ρ ↦ |ρ.im| < 11), zetaZeroOrder ρ ≤ zetaZeroCount 0 11 :=
    Finset.sum_le_sum_of_subset fun ρ hρ ↦ by
      obtain ⟨hζ, hre0, hre1, _⟩ := mem_zetaZerosInBox.mp (Finset.mem_filter.mp hρ).1
      exact mem_zetaZerosInBox.mpr ⟨hζ, hσ.trans hre0, hre1, (Finset.mem_filter.mp hρ).2.le⟩
  have hhi_eq : Z.filter (fun ρ ↦ ¬ |ρ.im| < 11) = Z_pos ∪ Z_neg := by
    ext ρ; simp only [Z_pos, Z_neg, Finset.mem_filter, Finset.mem_union, not_lt, le_abs]
    exact ⟨fun ⟨h, h12⟩ ↦ h12.elim (fun h1 ↦ Or.inl ⟨h, h1⟩) (fun h2 ↦ Or.inr ⟨h, by linarith⟩),
      fun h ↦ h.elim (fun ⟨hm, h1⟩ ↦ ⟨hm, Or.inl h1⟩) (fun ⟨hm, h2⟩ ↦ ⟨hm, Or.inr (by linarith)⟩)⟩
  have hconj_mem : ∀ z ∈ Z, conj z ∈ Z := fun z hz ↦ by
    obtain ⟨hζ, hre0, hre1, him⟩ := mem_zetaZerosInBox.mp hz
    exact mem_zetaZerosInBox.mpr ⟨by rw [riemannZeta_conj z, hζ, map_zero],
      by simpa using hre0, by simpa using hre1, by simpa using him⟩
  have hneg_eq : ∑ ρ ∈ Z_neg, zetaZeroOrder ρ = ∑ ρ ∈ Z_pos, zetaZeroOrder ρ :=
    Finset.sum_nbij (conj : ℂ → ℂ)
      (fun ρ hρ ↦ Finset.mem_filter.mpr ⟨hconj_mem ρ (Finset.mem_filter.mp hρ).1,
        by simp; linarith [(Finset.mem_filter.mp hρ).2]⟩)
      (fun a _ b _ h ↦ by simpa using congrArg conj h)
      (fun w hw ↦ ⟨conj w, Finset.mem_filter.mpr ⟨hconj_mem w (Finset.mem_filter.mp hw).1,
        by simp; linarith [(Finset.mem_filter.mp hw).2]⟩, Complex.conj_conj w⟩)
      (fun ρ _ ↦ (zetaZeroOrder_conj ρ).symm)
  exact_mod_cast (show ∑ ρ ∈ Z, zetaZeroOrder ρ ≤ zetaZeroCount 0 11 +
      2 * ∑ ρ ∈ Z_pos, zetaZeroOrder ρ by
    rw [← Finset.sum_filter_add_sum_filter_not Z (fun ρ ↦ |ρ.im| < 11) zetaZeroOrder,
      hhi_eq, Finset.sum_union (Finset.disjoint_left.mpr fun ρ h1 h2 ↦ by
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]), hneg_eq]; omega)

/-! ### 2. Auxiliary Mollified Function $f_X(s) = 1 - (1 - \zeta(s) M_X(s))^2$ -/

/-- Littlewood's auxiliary mollified function $f_X(s) = 1 - (1 - \zeta(s) M_X(s))^2$. -/
@[expose] noncomputable def littlewoodFn (X : ℕ) (s : ℂ) : ℂ :=
  1 - (1 - riemannZeta s * mollifierDirichlet X s) ^ 2

/-- Definitional expansion of `littlewoodFn`. -/
theorem littlewoodFn_def (X : ℕ) (s : ℂ) :
    littlewoodFn X s = 1 - (1 - riemannZeta s * mollifierDirichlet X s) ^ 2 := rfl

/-- The finite Dirichlet polynomial `mollifierDirichlet X` is analytic everywhere on `ℂ`. -/
theorem analyticAt_mollifierDirichlet_local (X : ℕ) (s : ℂ) :
    AnalyticAt ℂ (mollifierDirichlet X) s := by
  have heq : mollifierDirichlet X = fun w : ℂ ↦
      ∑ m ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius m : ℂ) *
        Complex.exp (-w * (Real.log m : ℂ)) := by
    ext w; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1; congr 1
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)), ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg m), mul_comm]
  rw [heq]; exact Differentiable.analyticAt (fun w : ℂ ↦ DifferentiableAt.fun_sum fun m _ ↦
    (Complex.differentiableAt_exp.comp w (differentiableAt_id.neg.mul_const _)).const_mul _) s

/-- `littlewoodFn X` is analytic at every complex point `s ≠ 1`. -/
theorem analyticAt_littlewoodFn (X : ℕ) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (littlewoodFn X) s :=
  analyticAt_const.sub ((analyticAt_const.sub
    ((analyticOn_riemannZeta s hs).mul (analyticAt_mollifierDirichlet_local X s))).pow 2)

/-- Uniform proximity of `littlewoodFn X s` to `1` on the half-plane `2 ≤ s.re` for
`2560000 ≤ X`. -/
theorem norm_littlewoodFn_sub_one_le {X : ℕ} (hX : 2560000 ≤ X) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖littlewoodFn X s - 1‖ ≤ 1 / 16 ∧ 3 / 4 ≤ ‖littlewoodFn X s‖ ∧
      |Real.log ‖littlewoodFn X s‖| ≤ 1 / 2 ∧
      |Real.log ‖littlewoodFn X s‖| ≤ 320000 / (X : ℝ) := by
  have hs1 : 1 < s.re := by linarith
  obtain ⟨hLsum, hLeq⟩ := LSeries_mollifierConv_eq X hs1
  obtain ⟨_, htail⟩ := norm_tsum_mollifierConv_tail_le X (by omega : 2 ≤ X) (by linarith : 3 / 2 ≤
    s.re)
  have hdecomp : riemannZeta s * mollifierDirichlet X s - 1 =
      ∑' k : ℕ, LSeries.term (mollifierConv X) s (X + 1 + k) := by
    have hshift : HasSum (fun k ↦ LSeries.term (mollifierConv X) s (X + 1 + k))
        (riemannZeta s * mollifierDirichlet X s -
          ∑ i ∈ Finset.range (X + 1), LSeries.term (mollifierConv X) s i) := by
      have h0 : HasSum (fun n ↦ LSeries.term (mollifierConv X) s (n + (X + 1)))
          (LSeries (mollifierConv X) s -
            ∑ i ∈ Finset.range (X + 1), LSeries.term (mollifierConv X) s i) :=
        (hasSum_nat_add_iff' (X + 1)).mpr (Summable.hasSum hLsum)
      rw [hLeq] at h0
      exact h0.congr_fun fun k ↦ congrArg _ (add_comm (X + 1) k)
    suffices hsum0 : ∑ i ∈ Finset.range (X + 1), LSeries.term (mollifierConv X) s i = 1 by
      rw [hshift.tsum_eq, hsum0]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 1 < X + 1)),
      LSeries.term_of_ne_zero one_ne_zero, Nat.cast_one, one_cpow, div_one,
      mollifierConv_one (by omega : 1 ≤ X), add_eq_left]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    obtain ⟨hne1, hlt⟩ := Finset.mem_erase.mp hn; rw [Finset.mem_range] at hlt
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, mollifierConv_eq_zero_of_le (by omega) (by omega), zero_div]
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hsqrtX : 1600 ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by norm_num) hX_pos.le]; exact_mod_cast (by omega : 1600 ^ 2 ≤ X)
  have hlogX : 1 + Real.log X ≤ 2 * Real.sqrt X := by
    have : Real.log X = 2 * Real.log (Real.sqrt X) := by rw [Real.log_sqrt hX_pos.le]; ring
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hX_pos)]
  have hsub1_sqrt : ‖1 - riemannZeta s * mollifierDirichlet X s‖ ≤ 400 / Real.sqrt X := by
    rw [norm_sub_rev, hdecomp]; have h1 : (X : ℝ) ^ (1 - s.re) ≤ (X : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith)
    have hlog_nn : 0 ≤ 1 + Real.log X := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ X)]
    refine htail.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
      hlog_nn).trans ((mul_le_mul_of_nonneg_left hlogX (by positivity)).trans_eq ?_))
    calc 200 * (X : ℝ)⁻¹ * (2 * Real.sqrt X)
        = (400 * Real.sqrt X) / (Real.sqrt X * Real.sqrt X) := by
            rw [Real.mul_self_sqrt hX_pos.le]; ring
      _ = 400 / Real.sqrt X := mul_div_mul_right 400 _ (Real.sqrt_pos.mpr hX_pos).ne'
  have hsub1 : ‖1 - riemannZeta s * mollifierDirichlet X s‖ ≤ 1 / 4 :=
    hsub1_sqrt.trans ((div_le_iff₀ (Real.sqrt_pos.mpr hX_pos)).mpr (by nlinarith))
  have heq_f : littlewoodFn X s - 1 = -((1 - riemannZeta s * mollifierDirichlet X s) ^ 2) := by
    dsimp only [littlewoodFn]; ring
  have hdiff_X : ‖littlewoodFn X s - 1‖ ≤ 160000 / (X : ℝ) := by
    rw [heq_f, norm_neg, norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hsub1_sqrt 2).trans_eq
      (by rw [div_pow, Real.sq_sqrt hX_pos.le]; norm_num)
  have hdiff : ‖littlewoodFn X s - 1‖ ≤ 1 / 16 := by
    rw [heq_f, norm_neg, norm_pow]
    nlinarith [norm_nonneg (1 - riemannZeta s * mollifierDirichlet X s)]
  have hlo : 3 / 4 ≤ ‖littlewoodFn X s‖ := by
    have := norm_sub_norm_le (1 : ℂ) (littlewoodFn X s); rw [norm_one, norm_sub_rev] at this
    linarith
  have hn_pos : 0 < ‖littlewoodFn X s‖ := by linarith
  have hlog_le : Real.log ‖littlewoodFn X s‖ ≤ ‖littlewoodFn X s - 1‖ :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by
      simpa only [norm_one] using norm_sub_norm_le (littlewoodFn X s) 1)
  have hlog_bd : |Real.log ‖littlewoodFn X s‖| ≤ 1 / 2 := by
    rw [abs_le]; refine ⟨?_, by linarith⟩
    have := Real.one_sub_inv_le_log_of_pos hn_pos
    have : ‖littlewoodFn X s‖⁻¹ ≤ 4 / 3 := by rw [inv_le_comm₀ hn_pos (by norm_num)]; linarith
    linarith
  have hlog_X : |Real.log ‖littlewoodFn X s‖| ≤ 320000 / (X : ℝ) := by
    have htri := abs_le.mp ((abs_norm_sub_norm_le (littlewoodFn X s) 1).trans
      (by simpa only [norm_one] using hdiff_X))
    rw [norm_one] at htri; have htri1 := htri.1; have htri2 := htri.2
    have hX_nn : 0 ≤ 160000 / (X : ℝ) := by positivity
    have h2X : 320000 / (X : ℝ) = 2 * (160000 / (X : ℝ)) := by ring
    rw [abs_le]; refine ⟨?_, by linarith⟩
    have hinv := Real.one_sub_inv_le_log_of_pos hn_pos
    rcases le_or_gt 1 ‖littlewoodFn X s‖ with hge1 | hlt1
    · have : ‖littlewoodFn X s‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1; linarith
    · have h1 : 1 - ‖littlewoodFn X s‖⁻¹ = -((1 - ‖littlewoodFn X s‖) / ‖littlewoodFn X s‖) := by
        field_simp [hn_pos.ne']; ring
      have h2 : (1 - ‖littlewoodFn X s‖) / ‖littlewoodFn X s‖ ≤ 2 * (1 - ‖littlewoodFn X s‖) := by
        rw [div_le_iff₀ hn_pos]; nlinarith
      linarith
  exact ⟨hdiff, hlo, hlog_bd, hlog_X⟩

/-- Coordinate bounds extracted from `dist z (x + y * I) ≤ r`. -/
theorem abs_re_im_sub_add_mul_I {z : ℂ} {x y r : ℝ}
    (h : dist z ((x : ℂ) + (y : ℂ) * I) ≤ r) : |z.re - x| ≤ r ∧ |z.im - y| ≤ r := by
  rw [dist_eq_norm] at h
  exact ⟨by simpa using (Complex.abs_re_le_norm (z - ((x : ℂ) + (y : ℂ) * I))).trans h,
    by simpa using (Complex.abs_im_le_norm (z - ((x : ℂ) + (y : ℂ) * I))).trans h⟩

/-- Pointwise comparison $\log \|f_X(s)\| \le 2 \|\psi_X(s)\|^2$ for $\mathrm{Im}(s) \ge 8$. -/
theorem log_norm_littlewoodFn_le_two_mul_norm_sq_mollifiedPsi (X : ℕ) {s : ℂ}
    (him8 : 8 ≤ s.im) :
    Real.log ‖littlewoodFn X s‖ ≤ 2 * ‖mollifiedPsi X s‖ ^ 2 := by
  have hle : ‖littlewoodFn X s‖ ≤ 1 + ‖riemannZeta s * mollifierDirichlet X s - 1‖ ^ 2 := by
    dsimp only [littlewoodFn]
    refine (norm_sub_le _ _).trans_eq (by rw [norm_one, norm_pow, norm_sub_rev])
  rcases le_or_gt ‖littlewoodFn X s‖ 0 with h0 | hpos
  · rw [le_antisymm h0 (norm_nonneg _), Real.log_zero]; positivity
  · exact (Real.log_le_sub_one_of_pos hpos).trans
      ((by linarith : ‖littlewoodFn X s‖ - 1 ≤ ‖riemannZeta s * mollifierDirichlet X s - 1‖ ^ 2
        ).trans (norm_zeta_mul_mollifier_sub_one_sq_le X him8))

/-- Polynomial upper bound on `‖littlewoodFn X s‖` in `1 / 8 ≤ s.re ≤ 4`, `8 ≤ |s.im|`. -/
theorem exists_norm_littlewoodFn_le : ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ (X : ℕ) (s : ℂ),
      1 / 8 ≤ s.re → s.re ≤ 4 → 8 ≤ |s.im| →
      ‖littlewoodFn X s‖ ≤ C * ((X : ℝ) + 1) ^ (2 : ℕ) * (1 + |s.im|) ^ A := by
  obtain ⟨Cζ, Aζ, hCζ, hAζ, hζ⟩ := exists_norm_riemannZeta_le_on_strip (1 / 8) 4
  refine ⟨16 * (Cζ + 1) ^ 2, 2 * Aζ, by positivity, by positivity, fun X s hlo hhi him ↦ ?_⟩
  have hζs := hζ s hlo hhi (by linarith)
  have hMs : ‖mollifierDirichlet X s‖ ≤ 2 * ((X : ℝ) + 1) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m ∈ Finset.Icc 1 X,
        ‖(ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s)‖ ≤ 1 := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      rw [norm_mul, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast_cpow_of_pos (by omega : 0 < m), neg_re]
      have hμ : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
      have hp : (m : ℝ) ^ (-s.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm1) (by linarith)
      exact (mul_le_mul hμ hp (Real.rpow_nonneg hm_pos.le (-s.re)) zero_le_one).trans_eq (mul_one 1)
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
    linarith [Nat.cast_nonneg (α := ℝ) X]
  have ha1 : (1 : ℝ) ≤ (1 + |s.im|) ^ Aζ :=
    Real.one_le_rpow (by linarith [abs_nonneg s.im]) hAζ
  have hb1 : (1 : ℝ) ≤ (X : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) X]
  have h1 : (1 : ℝ) ≤ ((X : ℝ) + 1) * (1 + |s.im|) ^ Aζ := by nlinarith
  have hprod : ‖1 - riemannZeta s * mollifierDirichlet X s‖ ≤
      2 * (Cζ + 1) * ((X : ℝ) + 1) * (1 + |s.im|) ^ Aζ := by
    refine ((by simpa [norm_mul] using norm_sub_le (1 : ℂ) (riemannZeta s * mollifierDirichlet X
      s) :
      _ ≤ ‖(1 : ℂ)‖ + ‖riemannZeta s‖ * ‖mollifierDirichlet X s‖)).trans ?_
    rw [norm_one]; have hmul : ‖riemannZeta s‖ * ‖mollifierDirichlet X s‖ ≤
        (Cζ * (1 + |s.im|) ^ Aζ) * (2 * ((X : ℝ) + 1)) := by gcongr
    have hsplit : 2 * (Cζ + 1) * ((X : ℝ) + 1) * (1 + |s.im|) ^ Aζ =
        (Cζ * (1 + |s.im|) ^ Aζ) * (2 * ((X : ℝ) + 1)) +
          2 * (((X : ℝ) + 1) * (1 + |s.im|) ^ Aζ) := by ring
    linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hprod 2
  have hpow2 : ((1 + |s.im|) ^ Aζ) ^ 2 = (1 + |s.im|) ^ (2 * Aζ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [abs_nonneg s.im])]; congr 1; ring
  have h1_le : (1 : ℝ) ≤ 12 * (Cζ + 1) ^ 2 * ((X : ℝ) + 1) ^ (2 : ℕ) * (1 + |s.im|) ^ (2 * Aζ) := by
    have ha : (1 : ℝ) ≤ (Cζ + 1) ^ 2 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ Cζ + 1)
    have hb : (1 : ℝ) ≤ ((X : ℝ) + 1) ^ (2 : ℕ) := one_le_pow₀ hb1
    have hc : (1 : ℝ) ≤ (1 + |s.im|) ^ (2 * Aζ) :=
      Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by positivity)
    have habc := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc
    linarith
  have h4 : (2 * (Cζ + 1) * ((X : ℝ) + 1) * (1 + |s.im|) ^ Aζ) ^ 2 =
      4 * (Cζ + 1) ^ 2 * ((X : ℝ) + 1) ^ (2 : ℕ) * (1 + |s.im|) ^ (2 * Aζ) := by
    rw [mul_pow, mul_pow, mul_pow, hpow2]; ring
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_pow] at *; rw [h4] at hsq; nlinarith

/-- The open upper right half-strip $\{z \in \mathbb{C} : 1/16 < \mathrm{Re}(z),\ 8 <
\mathrm{Im}(z)\}$. -/
@[expose] def upperStripSet : Set ℂ := {z : ℂ | 1 / 16 < z.re ∧ 8 < z.im}

/-- Membership characterization for `upperStripSet`. -/
theorem mem_upperStripSet {z : ℂ} : z ∈ upperStripSet ↔ 1 / 16 < z.re ∧ 8 < z.im := Iff.rfl

/-- `upperStripSet` is connected. -/
theorem isConnected_upperStripSet : IsConnected upperStripSet :=
  ⟨⟨(2 : ℂ) + (10 : ℂ) * I, mem_upperStripSet.mpr (by norm_num)⟩,
    Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ by
      have hx1 : 1 / 16 < x.re := hx.1; have hx2 : 8 < x.im := hx.2
      have hy1 : 1 / 16 < y.re := hy.1; have hy2 : 8 < y.im := hy.2
      exact ⟨by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp_all
        · simp only [add_re, smul_re, smul_eq_mul]; nlinarith, by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp_all
        · simp only [add_im, smul_im, smul_eq_mul]; nlinarith⟩⟩

/-- `littlewoodFn X` is analytic on `upperStripSet`. -/
theorem analyticOnNhd_littlewoodFn_upperStrip (X : ℕ) :
    AnalyticOnNhd ℂ (littlewoodFn X) upperStripSet := fun z hz ↦
  analyticAt_littlewoodFn X fun h ↦ by
    subst h; have h2 := (mem_upperStripSet.mp hz).2; norm_num at h2

/-! ### 3. Local Jensen Zero-Count and Borel–Carathéodory Derivative Bounds -/

private lemma meromorphicOrderAt_prod_sub_pow_aux {α : Type*} (s : Finset α)
    (m : α → ℕ) (f : α → ℂ) (z : ℂ) : meromorphicOrderAt (fun w : ℂ ↦ ∏ ρ ∈ s, (w - f ρ) ^ m ρ) z =
      ∑ ρ ∈ s, (if z = f ρ then ((m ρ : ℤ) : WithTop ℤ) else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, analyticAt_const.meromorphicOrderAt_eq,
      analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero]; rfl
  | insert a s has ih =>
    have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ w - f a) z :=
      (differentiable_id.sub_const (f a)).analyticAt z
    have hm1 : MeromorphicAt (fun w : ℂ ↦ (w - f a) ^ m a) z := (hsub_an.pow (m a)).meromorphicAt
    have hm2 : MeromorphicAt (fun w : ℂ ↦ ∏ ρ ∈ s, (w - f ρ) ^ m ρ) z :=
      ((Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const (f ρ)).pow (m ρ)
        ).analyticAt z).meromorphicAt
    rw [show (fun w : ℂ ↦ ∏ ρ ∈ insert a s, (w - f ρ) ^ m ρ) =
        (fun w : ℂ ↦ (w - f a) ^ m a) * (fun w : ℂ ↦ ∏ ρ ∈ s, (w - f ρ) ^ m ρ) by
          ext w; simp [Finset.prod_insert has],
      meromorphicOrderAt_mul hm1 hm2, ih, Finset.sum_insert has]
    congr 1; change meromorphicOrderAt ((fun w : ℂ ↦ w - f a) ^ m a) z = _
    rw [meromorphicOrderAt_pow hsub_an.meromorphicAt]; by_cases hza : z = f a
    · subst hza; simp [meromorphicOrderAt_id_sub_const]
    · simp only [hza, ↓reduceIte, hsub_an.meromorphicOrderAt_eq,
        hsub_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hza)]; rfl

private lemma exists_finset_zeros_closedBall {U : Set ℂ} (hU_conn : IsConnected U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) {c : ℂ} (hc : c ∈ U) (hfc : f c ≠ 0)
    {R : ℝ} (hR : closedBall c R ⊆ U) : ∃ Z : Finset ℂ, (∀ z ∈ Z, z ∈ closedBall c R ∧ f z = 0) ∧
      (∀ z ∈ closedBall c R, f z = 0 → z ∈ Z) := by
  classical
  have hsub_fin : {z ∈ closedBall c R | f z = 0}.Finite := by
    have hloc : ∀ z ∈ closedBall c R, ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
        ∀ w ∈ V, f w = 0 → w = z := fun z hz ↦ by
      rcases (hf z (hR hz)).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
      · exfalso; exact hfc ((hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
          hU_conn.isPreconnected (hR hz) (h0.filter_mono nhdsWithin_le_nhds).frequently) hc)
      · obtain ⟨V, hV, hV_open, hzV⟩ :=
          _root_.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne)
        exact ⟨V, hV_open, hzV, fun w hw hfw ↦ by_contra fun hne_wz ↦ hV w hw hne_wz hfw⟩
    choose V hV_open hzV hV_uniq using hloc
    obtain ⟨t, ht_sub, ht_cov⟩ := (isCompact_closedBall c R).elim_nhds_subcover
      (fun z ↦ if hz : z ∈ closedBall c R then V z hz else univ)
      (fun z hz ↦ by simp only [hz, ↓reduceDIte]; exact (hV_open z hz).mem_nhds (hzV z hz))
    refine t.finite_toSet.subset fun z ⟨hz_ball, hfz⟩ ↦ ?_
    obtain ⟨y, hy_t, hz_in⟩ := Set.mem_iUnion₂.mp (ht_cov hz_ball)
    simp only [ht_sub y hy_t, ↓reduceDIte] at hz_in
    simpa [hV_uniq y (ht_sub y hy_t) z hz_in hfz] using hy_t
  exact ⟨hsub_fin.toFinset, fun z hz ↦ by simpa using hsub_fin.mem_toFinset.mp hz,
    fun z hz hfz ↦ hsub_fin.mem_toFinset.mpr ⟨hz, hfz⟩⟩

/-- Factor out all zeros `Z` of an analytic function `f` on a connected open set `U` via
`toMeromorphicNFOn`. -/
theorem meromorphicNF_factor_out_zeros {U : Set ℂ} (hU_conn : IsConnected U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) {c : ℂ} (hc : c ∈ U) (hfc : f c ≠ 0)
    (Z : Finset ℂ) (hZ_all : ∀ z ∈ U, f z = 0 → z ∈ Z) :
    let P : ℂ → ℂ := fun z ↦ ∏ w ∈ Z, (z - w) ^ analyticOrderNatAt f w
    let q : ℂ → ℂ := toMeromorphicNFOn (fun z ↦ f z / P z) U
    AnalyticOnNhd ℂ q U ∧ (∀ z ∈ U, q z ≠ 0) ∧ (∀ z ∈ U, f z = P z * q z) := by
  intro P q; have hf_ord_ne_top : ∀ z ∈ U, analyticOrderAt f z ≠ ⊤ := fun z hz htop ↦
    hfc ((hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conn.isPreconnected hz
      ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently) hc)
  have hP_an : ∀ z, AnalyticAt ℂ P z := fun z ↦ (Differentiable.fun_finsetProd fun w _ ↦
    (differentiable_id.sub_const w).pow (analyticOrderNatAt f w)).analyticAt z
  have hP_ord : ∀ z ∈ U, meromorphicOrderAt P z =
      if z ∈ Z then ((analyticOrderNatAt f z : ℤ) : WithTop ℤ) else 0 := fun z _ ↦ by
    simpa [P, Finset.sum_ite_eq'] using
      meromorphicOrderAt_prod_sub_pow_aux Z (fun w ↦ analyticOrderNatAt f w) id z
  have hg_mer : MeromorphicOn (fun z ↦ f z / P z) U :=
    fun z hz ↦ (hf z hz).meromorphicAt.div (hP_an z).meromorphicAt
  have hq_nf : MeromorphicNFOn q U := meromorphicNFOn_toMeromorphicNFOn _ U
  have hq_ord : ∀ z ∈ U, meromorphicOrderAt q z = 0 := fun z hz ↦ by
    have hord_f : meromorphicOrderAt f z = ((analyticOrderNatAt f z : ℤ) : WithTop ℤ) := by
      rw [(hf z hz).meromorphicOrderAt_eq]; dsimp only [analyticOrderNatAt]
      rw [← ENat.natCast_toNat (hf_ord_ne_top z hz)]; simp
    rw [meromorphicOrderAt_toMeromorphicNFOn hg_mer hz, show (fun z ↦ f z / P z) = f / P from rfl,
      meromorphicOrderAt_div (hf z hz).meromorphicAt (hP_an z).meromorphicAt, hord_f, hP_ord z hz]
    by_cases hzZ : z ∈ Z
    · simp [hzZ]
    · simp [hzZ, analyticOrderNatAt,
        (hf z hz).analyticOrderAt_eq_zero.mpr fun h0 ↦ hzZ (hZ_all z hz h0)]
  have hq_an : AnalyticOnNhd ℂ q U := fun z hz ↦
    ((hq_nf hz).meromorphicOrderAt_nonneg_iff_analyticAt).mp (by rw [hq_ord z hz])
  refine ⟨hq_an, fun z hz ↦ ((hq_nf hz).meromorphicOrderAt_eq_zero_iff).mp (hq_ord z hz),
    fun z hz ↦ ?_⟩
  have hP_ne_nhds : ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 := by
    rcases (hP_an z).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exfalso; have htop : meromorphicOrderAt P z = ⊤ :=
        meromorphicOrderAt_eq_top_iff.mpr (h0.filter_mono nhdsWithin_le_nhds)
      rw [hP_ord z hz] at htop; split_ifs at htop <;> simp at htop
    · exact hne
  have hev : (fun w ↦ P w * q w) =ᶠ[𝓝[≠] z] f := by
    filter_upwards [hg_mer.toMeromorphicNFOn_eq_self_on_nhdsNE hz, hP_ne_nhds] with w hqw hPw
    dsimp only [q]; rw [hqw, mul_div_cancel₀ _ hPw]
  exact (tendsto_nhds_unique
    (((hP_an z).continuousAt.mul (hq_an z hz).continuousAt).mono_left nhdsWithin_le_nhds)
    (((hf z hz).continuousAt.mono_left nhdsWithin_le_nhds).congr' hev.symm)).symm

private lemma analyticAt_cauchy_deriv_bound {f : ℂ → ℂ} {c : ℂ} {R B : ℝ}
    (hR : 0 < R) (hd : DifferentiableOn ℂ f (closedBall c R))
    (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ B) : ‖deriv f c‖ ≤ B / R := by
  have hc_not : c ∉ sphere c |R| := by
    simp only [mem_sphere_iff_norm, sub_self, norm_zero]; rw [abs_of_pos hR]; exact hR.ne
  have hderiv : HasDerivAt (fun w ↦ (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z)
      ((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - c) ^ (-2 : ℤ) • f z) c :=
    (hasDerivAt_circleIntegral_sub_inv_smul
      ((hd.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR.le)
      hc_not).const_smul ((2 * π * I : ℂ)⁻¹)
  have hev : (fun w ↦ (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z) =ᶠ[𝓝 c] f := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with w hw
    rw [hd.circleIntegral_sub_inv_smul hw, inv_smul_smul₀ (by simp [I_ne_zero])]
  rw [← hev.deriv_eq, hderiv.deriv]
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (C := B / R ^ 2)
    hR.le fun z hz ↦ ?_).trans_eq (by field_simp [hR.ne'])
  have hz' := hz; rw [mem_sphere, dist_eq_norm] at hz
  rw [norm_smul, norm_zpow, hz, zpow_neg, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hb z hz') (by positivity)

/-- Local Jensen zero-count bound and Borel–Carathéodory logarithmic-derivative estimate for
`littlewoodFn X` on discs centered at `2 + t₀ * I`. -/
theorem exists_jensen_and_logDeriv_ball_le : ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (X : ℕ) (t₀ : ℝ),
      Real.exp 34 ≤ T → 2560000 ≤ X → (X : ℝ) ≤ T → 10 ≤ t₀ → t₀ ≤ T + 1 →
      let c : ℂ := (2 : ℂ) + (t₀ : ℂ) * I
      ∀ (Z_loc : Finset ℂ), (∀ z ∈ Z_loc, z ∈ closedBall c (7 / 4) ∧ littlewoodFn X z = 0) →
        (∀ z ∈ closedBall c (7 / 4), littlewoodFn X z = 0 → z ∈ Z_loc) →
        ((∑ z ∈ Z_loc, analyticOrderNatAt (littlewoodFn X) z : ℕ) : ℝ) ≤ C * Real.log T ∧
        ∃ q : ℂ → ℂ, AnalyticOnNhd ℂ q (ball c (7 / 4)) ∧ (∀ z ∈ ball c (7 / 4), q z ≠ 0) ∧
          (∀ z ∈ ball c (7 / 4), littlewoodFn X z =
            (∏ w ∈ Z_loc, (z - w) ^ analyticOrderNatAt (littlewoodFn X) w) * q z) ∧
          (∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
            ‖logDeriv q ((u : ℂ) + (t₀ : ℂ) * I)‖ ≤ C * Real.log T) := by
  obtain ⟨Cf, Af, hCf, hAf, hf_bd⟩ := exists_norm_littlewoodFn_le
  set hlog_rat : ℝ := Real.log ((15 / 8 : ℝ) / (7 / 4 : ℝ))
  have hlog_rat_pos : 0 < hlog_rat := Real.log_pos (by norm_num)
  set K_M : ℝ := Cf * 4 ^ (2 : ℕ) * 4 ^ Af
  set C₁ : ℝ := (Real.log (max (4 / 3) ((4 / 3) * K_M)) + (2 + Af) + 1) / hlog_rat + 1
  set K_B : ℝ := Real.log (max (4 / 3) ((4 / 3) * K_M)) + (2 + Af) + C₁ * Real.log 64 + 1
  have hC₁_pos : 0 < C₁ := by
    have := Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 4 / 3)
      (le_max_left (4 / 3 : ℝ) ((4 / 3) * K_M)))
    dsimp only [C₁]; positivity
  refine ⟨max C₁ (800 * K_B), lt_of_lt_of_le hC₁_pos (le_max_left _ _),
    fun T X t₀ hT hX hXT ht₀_lo ht₀_hi Z_loc hZ_mem hZ_all ↦ ?_⟩
  set c : ℂ := (2 : ℂ) + (t₀ : ℂ) * I; have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 34) hT
  have hlogT : 34 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 34) hT
  have hlogT1 : 1 ≤ Real.log T := by linarith
  have hf_an := analyticOnNhd_littlewoodFn_upperStrip X
  have hball_sub : closedBall c (15 / 8) ⊆ upperStripSet := fun z hz ↦ by
    obtain ⟨hre, him⟩ := abs_re_im_sub_add_mul_I (mem_closedBall.mp hz)
    exact ⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp him).1]⟩
  have hc_mem_U₀ : c ∈ upperStripSet := hball_sub (mem_closedBall_self (by norm_num))
  have hc_re : 2 ≤ c.re := (by simp [c])
  have hfc_lo := (norm_littlewoodFn_sub_one_le hX hc_re).2.1
  have hfc_ne : littlewoodFn X c ≠ 0 := norm_pos_iff.mp (by linarith)
  set M : ℝ := max 1 (K_M * T ^ (2 + Af))
  have hf_le_M : ∀ z ∈ closedBall c (15 / 8), ‖littlewoodFn X z‖ ≤ M := fun z hz ↦ by
    obtain ⟨hre, him⟩ := abs_re_im_sub_add_mul_I (mem_closedBall.mp hz)
    have ⟨hre1, hre2⟩ := abs_le.mp hre; have ⟨him1, him2⟩ := abs_le.mp him
    simp only [Nat.cast_ofNat] at hre1 hre2; have hz_im_lo : 8 ≤ z.im := by linarith
    have him4T : 1 + |z.im| ≤ 4 * T := by rw [abs_of_pos (by linarith)]; linarith
    have h2 := mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : (X : ℝ) + 1 ≤ 4 * T) 2)
      (Real.rpow_le_rpow (by positivity) him4T hAf) (by positivity) (by positivity)
    have h2' : Cf * ((X : ℝ) + 1) ^ (2 : ℕ) * (1 + |z.im|) ^ Af ≤
        Cf * ((4 * T) ^ (2 : ℕ) * (4 * T) ^ Af) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hCf.le
    have h3 : Cf * ((4 * T) ^ (2 : ℕ) * (4 * T) ^ Af) = K_M * T ^ (2 + Af) := by
      rw [mul_pow, Real.mul_rpow (by norm_num) hT_pos.le, ← Real.rpow_natCast T 2]
      calc Cf * (4 ^ (2 : ℕ) * T ^ (2 : ℝ) * (4 ^ Af * T ^ Af))
          = (Cf * 4 ^ (2 : ℕ) * 4 ^ Af) * (T ^ (2 : ℝ) * T ^ Af) := by ring
        _ = K_M * T ^ (2 + Af) := by rw [← Real.rpow_add hT_pos]
    exact (hf_bd X z (by linarith) (by linarith)
      (by rw [abs_of_pos (by linarith)]; exact hz_im_lo)).trans
      (h2'.trans ((le_of_eq h3).trans (le_max_right _ _)))
  have hlog_M_le : Real.log ((4 / 3) * M) ≤
      (Real.log (max (4 / 3) ((4 / 3) * K_M)) + (2 + Af)) * Real.log T := by
    have hTpow1 : (1 : ℝ) ≤ T ^ (2 + Af) := Real.one_le_rpow (by linarith) (by linarith)
    have hM_prod : (4 / 3) * M ≤ max (4 / 3) ((4 / 3) * K_M) * T ^ (2 + Af) := by
      dsimp only [M]; rcases le_total 1 (K_M * T ^ (2 + Af)) with hle | hge
      · rw [max_eq_right hle, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · rw [max_eq_left hge]; nlinarith [le_max_left (4 / 3) ((4 / 3) * K_M)]
    refine (Real.log_le_log (by positivity) hM_prod).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hT_pos]
    nlinarith [Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 4 / 3)
      (le_max_left (4 / 3 : ℝ) ((4 / 3) * K_M)))]
  set N_loc : ℕ := ∑ z ∈ Z_loc, analyticOrderNatAt (littlewoodFn X) z
  have hN_le : (N_loc : ℝ) ≤ C₁ * Real.log T := by
    have hj := (hf_an.mono hball_sub).zeroCount_le (r := 7 / 4) (R := 15 / 8) (by norm_num)
      (by norm_num) (le_max_left _ _) hfc_ne (fun z hz ↦ hf_le_M z (sphere_subset_closedBall hz))
      upperStripSet (fun z hz ↦ (hZ_mem z (Finset.mem_coe.mp hz)).1)
    have hcount_eq : (TauCeti.zeroCount (littlewoodFn X) upperStripSet (Z_loc : Set ℂ) : ℝ) =
        (N_loc : ℝ) := by
      rw [TauCeti.zeroCount_def, finsum_mem_coe_finset]; norm_cast; dsimp only [N_loc]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hzU := hball_sub (closedBall_subset_closedBall (by norm_num) (hZ_mem z hz).1)
      have hne_top : analyticOrderAt (littlewoodFn X) z ≠ ⊤ := fun htop ↦
        hfc_ne ((hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
          isConnected_upperStripSet.isPreconnected hzU
          ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently) hc_mem_U₀)
      rw [MeromorphicOn.divisor_apply (hf_an.meromorphicOn) hzU,
        (hf_an z hzU).meromorphicOrderAt_eq, analyticOrderNatAt, ← ENat.natCast_toNat hne_top]; simp
    rw [hcount_eq] at hj; refine hj.trans ((div_le_div_of_nonneg_right ((Real.log_le_log
      (by positivity) ((div_le_iff₀ (by linarith)).mpr (by nlinarith [show 0 ≤ M by positivity] :
        M ≤ (4 / 3) * M * ‖littlewoodFn X c‖))).trans hlog_M_le) hlog_rat_pos.le).trans ?_)
    rw [show C₁ * Real.log T = ((Real.log (max (4 / 3) ((4 / 3) * K_M)) + (2 + Af) + 1) *
        Real.log T) / hlog_rat + 1 * Real.log T by dsimp only [C₁]; ring]
    exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right
      (show (Real.log (max (4 / 3) (4 / 3 * K_M)) + (2 + Af)) * Real.log T ≤
        (Real.log (max (4 / 3) (4 / 3 * K_M)) + (2 + Af) + 1) * Real.log T by nlinarith)
      hlog_rat_pos.le) (show (0 : ℝ) ≤ 1 * Real.log T by positivity)
  obtain ⟨Z_big, hZbig_mem, hZbig_all⟩ := exists_finset_zeros_closedBall isConnected_upperStripSet
    hf_an hc_mem_U₀ hfc_ne hball_sub
  set q_big : ℂ → ℂ := toMeromorphicNFOn (fun z ↦ littlewoodFn X z /
    ∏ w ∈ Z_big, (z - w) ^ analyticOrderNatAt (littlewoodFn X) w) (ball c (15 / 8))
  obtain ⟨hq_big_an, hq_big_ne, hf_big_eq⟩ := meromorphicNF_factor_out_zeros
    ((convex_ball c (15 / 8)).isConnected (nonempty_ball.mpr (by norm_num)))
    (hf_an.mono (ball_subset_closedBall.trans hball_sub)) (mem_ball_self (by norm_num)) hfc_ne Z_big
    (fun z hz hfz ↦ hZbig_all z (ball_subset_closedBall hz) hfz)
  set P_loc : ℂ → ℂ := fun z ↦ ∏ w ∈ Z_loc, (z - w) ^ analyticOrderNatAt (littlewoodFn X) w
  set q : ℂ → ℂ := fun z ↦
    (∏ w ∈ Z_big \ Z_loc, (z - w) ^ analyticOrderNatAt (littlewoodFn X) w) * q_big z
  have hf_eq_Pq : ∀ z ∈ ball c (15 / 8), littlewoodFn X z = P_loc z * q z := fun z hz ↦ by
    rw [hf_big_eq z hz]; dsimp only [P_loc, q]; rw [← mul_assoc, ← Finset.prod_sdiff fun w hw ↦
      hZbig_all w (closedBall_subset_closedBall (by norm_num) (hZ_mem w hw).1) (hZ_mem w hw).2,
      mul_comm (∏ x ∈ Z_big \ Z_loc, _)]
  have hq_an_big : AnalyticOnNhd ℂ q (ball c (15 / 8)) := fun z hz ↦
    ((Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _).analyticAt z
      ).mul (hq_big_an z hz)
  have hq_an : AnalyticOnNhd ℂ q (ball c (7 / 4)) :=
    hq_an_big.mono (ball_subset_ball (by norm_num))
  have hq_ne : ∀ z ∈ ball c (7 / 4), q z ≠ 0 := fun z hz ↦
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun w hw ↦ pow_ne_zero _ (sub_ne_zero.mpr fun hzw ↦ by
      subst hzw; exact (Finset.mem_sdiff.mp hw).2
        (hZ_all z (ball_subset_closedBall hz) (hZbig_mem z (Finset.mem_sdiff.mp hw).1).2)))
      (hq_big_ne z (ball_subset_ball (by norm_num) hz))
  have hq_sub_an : AnalyticOnNhd ℂ q (closedBall c (29 / 16)) :=
    hq_an_big.mono fun z hz ↦
      mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by norm_num : (29 / 16 : ℝ) < 15 / 8))
  have hq_cl : ∀ z ∈ closedBall c (29 / 16), ‖q z‖ ≤ M * (16 : ℝ) ^ N_loc := fun z hz ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
      ⟨hq_sub_an.differentiableOn,
        by rw [isClosed_closedBall.closure_eq]; exact hq_sub_an.continuousOn⟩
      (by rw [frontier_closedBall c (by norm_num)]; intro w hw
          have hw_ball : w ∈ ball c (15 / 8) := by rw [mem_ball]; rw [mem_sphere] at hw; linarith
          have hP_lo : ((1 / 16 : ℝ)) ^ N_loc ≤ ‖P_loc w‖ := by
            dsimp only [P_loc, N_loc]; rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
            simp_rw [norm_pow]
            refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (by norm_num) _) fun ρ hρ ↦ ?_
            have htri := dist_triangle w ρ c
            have hρ_d := mem_closedBall.mp (hZ_mem ρ hρ).1; have hw_d := mem_sphere.mp hw
            have hwρ : (1 / 16 : ℝ) ≤ ‖w - ρ‖ := by rw [← dist_eq_norm]; linarith
            exact pow_le_pow_left₀ (by positivity) hwρ _
          have hq_norm : ‖q w‖ = ‖littlewoodFn X w‖ / ‖P_loc w‖ :=
            eq_div_of_mul_eq (lt_of_lt_of_le (by positivity) hP_lo).ne' (by
              have := congrArg norm (hf_eq_Pq w hw_ball); rw [norm_mul, mul_comm] at this
              exact this.symm)
          rw [hq_norm]; exact (div_le_div₀ (by positivity)
            (hf_le_M w (ball_subset_closedBall hw_ball)) (by positivity) hP_lo).trans_eq
            (by rw [one_div, inv_pow, div_inv_eq_mul]))
      (by rw [isClosed_closedBall.closure_eq]; exact hz)
  have hqc_lo : (3 / 4 : ℝ) / (4 : ℝ) ^ N_loc ≤ ‖q c‖ := by
    have hPc_le : ‖P_loc c‖ ≤ (4 : ℝ) ^ N_loc := by
      dsimp only [P_loc, N_loc]; rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]; simp_rw [norm_pow]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun w hw ↦ ?_
      have hcw : ‖c - w‖ ≤ (4 : ℝ) := by
        have := mem_closedBall.mp (hZ_mem w hw).1
        rw [dist_comm, dist_eq_norm] at this; linarith
      exact pow_le_pow_left₀ (norm_nonneg _) hcw _
    have hfnorm : ‖littlewoodFn X c‖ = ‖P_loc c‖ * ‖q c‖ := by
      rw [hf_eq_Pq c (mem_ball_self (by norm_num)), norm_mul]
    rw [div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg (q c)]
  have : ContractibleSpace (ball c (7 / 4)) := Metric.contractibleSpace_ball (by norm_num)
  obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    (SimplyConnectedSpace.ofContractible (ball c (7 / 4)))
    isOpen_ball (fun z hz ↦ (hq_an z hz).differentiableWithinAt)
    fun ⟨z, hz, hqz0⟩ ↦ hq_ne z hz hqz0
  set H : ℂ → ℂ := fun w ↦ L (c + w) - L c
  have hH_diff : DifferentiableOn ℂ H (ball 0 (13 / 8)) :=
    (hLd.comp (differentiable_id.const_add c).differentiableOn fun u hu ↦ by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hu).trans (by norm_num)).sub_const _
  have hH_re : ∀ w ∈ ball 0 (13 / 8), (H w).re ≤ K_B * Real.log T := fun w hw ↦ by
    have hw_norm : ‖w‖ < 13 / 8 := mem_ball_zero_iff.mp hw
    have hcw_cl : c + w ∈ closedBall c (29 / 16) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith
    have hcw_ball : c + w ∈ ball c (7 / 4) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
    have hLre : ∀ z (hz : z ∈ ball c (7 / 4)), (L z).re = Real.log ‖q z‖ := fun z hz ↦ by
      rw [← Real.log_exp (L z).re, ← Complex.norm_exp, show Complex.exp (L z) = q z from hLeq hz]
    have hratio : ‖q (c + w)‖ / ‖q c‖ ≤ (4 / 3) * M * (64 : ℝ) ^ N_loc :=
      (div_le_div₀ (by positivity) (hq_cl (c + w) hcw_cl) (by positivity) hqc_lo).trans_eq (by
        rw [div_div_eq_mul_div, div_eq_mul_inv, mul_assoc M, ← mul_pow]
        norm_num; ring)
    have h64_pos : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
    have hq_rat_pos : 0 < ‖q (c + w)‖ / ‖q c‖ := div_pos
      (norm_pos_iff.mpr (hq_ne _ hcw_ball))
      (norm_pos_iff.mpr (hq_ne _ (mem_ball_self (by norm_num))))
    refine ((by simp only [H, sub_re]; rw [hLre _ hcw_ball, hLre _ (mem_ball_self (by norm_num)),
      ← Real.log_div (norm_pos_iff.mpr (hq_ne _ hcw_ball)).ne'
        (norm_pos_iff.mpr (hq_ne _ (mem_ball_self (by norm_num)))).ne'] :
      (H w).re = Real.log (‖q (c + w)‖ / ‖q c‖)).le.trans
      (((Real.log_le_log hq_rat_pos hratio).trans_eq
        (by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow])).trans ?_))
    have : Real.log ((4 / 3) * M) + (N_loc : ℝ) * Real.log 64 ≤ (Real.log (max (4 / 3)
      ((4 / 3) * K_M)) + (2 + Af)) * Real.log T + (C₁ * Real.log T) * Real.log 64 := by gcongr
    dsimp only [K_B]; nlinarith
  have hKB_pos : 0 < K_B := by
    have h1 := Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 4 / 3)
      (le_max_left (4 / 3 : ℝ) ((4 / 3) * K_M)))
    have h2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 64)
    dsimp only [K_B]; positivity
  have hlogT_pos : 0 < Real.log T := by linarith
  have hH_ball : ∀ w ∈ closedBall (0 : ℂ) (25 / 16), ‖H w‖ ≤ 50 * K_B * Real.log T := fun w hw ↦ by
    have hw_norm : ‖w‖ ≤ 25 / 16 := by simpa using mem_closedBall.mp hw
    have hbc := Complex.borelCaratheodory_zero (M := K_B * Real.log T) (R := 13 / 8) (z := w)
      (mul_pos hKB_pos hlogT_pos) hH_diff hH_re (by norm_num)
      (by rw [mem_ball_zero_iff]; linarith) (by simp [H])
    have hdiv : 2 * (K_B * Real.log T) * ‖w‖ / (13 / 8 - ‖w‖) ≤
        (2 * (K_B * Real.log T) * (25 / 16)) / (1 / 16 : ℝ) :=
      div_le_div₀ (by positivity) (by gcongr) (by norm_num) (by linarith)
    exact hbc.trans (hdiv.trans_eq (by ring))
  refine ⟨hN_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogT_pos.le),
    q, hq_an, hq_ne, fun z hz ↦ hf_eq_Pq z (ball_subset_ball (by norm_num) hz), fun u hu ↦ ?_⟩
  set w₀ : ℂ := ((u - 2 : ℝ) : ℂ); have hw₀_norm : ‖w₀‖ ≤ 3 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu.1, hu.2]
  have hsub_cl : closedBall w₀ (1 / 16) ⊆ closedBall (0 : ℂ) (25 / 16) := fun z hz ↦ by
    rw [mem_closedBall, dist_zero_right]; rw [mem_closedBall, dist_eq_norm] at hz
    linarith [norm_le_norm_sub_add z w₀]
  have hcw₀ : c + w₀ = (u : ℂ) + (t₀ : ℂ) * I := by dsimp only [c, w₀]; push_cast; ring
  have hmem_b : c + w₀ ∈ ball c (7 / 4) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
  rw [← (by
    dsimp only [H]; rw [deriv_sub_const, deriv_comp_const_add L c w₀, hcw₀,
      TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hLd hLeq (hcw₀ ▸ hmem_b)] :
    deriv H w₀ = logDeriv q ((u : ℂ) + (t₀ : ℂ) * I))]
  exact (analyticAt_cauchy_deriv_bound (f := H) (c := w₀) (R := 1 / 16)
    (B := 50 * K_B * Real.log T) (by norm_num)
    (hH_diff.mono (hsub_cl.trans (closedBall_subset_ball (by norm_num))))
    (fun z hz ↦ hH_ball z (hsub_cl (sphere_subset_closedBall hz)))).trans
    ((by ring : 50 * K_B * Real.log T / (1 / 16) = 800 * K_B * Real.log T).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogT_pos.le))

/-! ### 4. Blaschke Reflection and Local Rectangle Segment Estimates -/

/-- Pick a point in `(a, b)` at distance at least `(b - a) / (4 * (S.card + 1))` from every element
of `S`. -/
theorem exists_avoid_finset_Ioo {a b : ℝ} (hab : a < b) (S : Finset ℝ) :
    ∃ x ∈ Set.Ioo a b, ∀ s ∈ S, (b - a) / (4 * ((S.card : ℝ) + 1)) ≤ |x - s| := by
  classical
  set N : ℕ := S.card; set d : ℝ := (b - a) / (4 * ((N : ℝ) + 1))
  let pt : ℕ → ℝ := fun k ↦ a + ((k : ℝ) + 1) * (b - a) / ((N : ℝ) + 2)
  have hsep : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → 2 * d ≤ |pt k₁ - pt k₂| := fun k₁ k₂ hne ↦ by
    have hk_ge : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_of_neg (by exact_mod_cast (by omega : (k₁ : ℤ) - k₂ < 0))]
        linarith [show (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) by exact_mod_cast hlt]
      · rw [abs_of_pos (by exact_mod_cast (by omega : (0 : ℤ) < k₁ - k₂))]
        linarith [show (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) by exact_mod_cast hgt]
    have hpt_eq : |pt k₁ - pt k₂| = |(k₁ : ℝ) - (k₂ : ℝ)| * ((b - a) / ((N : ℝ) + 2)) := by
      dsimp only [pt]; rw [show a + ((k₁ : ℝ) + 1) * (b - a) / ((N : ℝ) + 2) -
        (a + ((k₂ : ℝ) + 1) * (b - a) / ((N : ℝ) + 2)) =
        ((k₁ : ℝ) - (k₂ : ℝ)) * ((b - a) / ((N : ℝ) + 2)) by ring, abs_mul,
        abs_of_pos (div_pos (sub_pos.mpr hab) (by positivity))]
    rw [hpt_eq]; exact ((by dsimp only [d]; field_simp; ring :
      2 * d = (b - a) / (2 * ((N : ℝ) + 1))).trans_le (div_le_div_of_nonneg_left
      (sub_pos.mpr hab).le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) N]))).trans
      (le_mul_of_one_le_left (by positivity) hk_ge)
  let bad : Finset ℕ := S.biUnion fun s ↦ (Finset.range (N + 1)).filter fun k ↦ |pt k - s| < d
  have hbad_card : bad.card ≤ N :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun s _ ↦ Finset.card_le_one.mpr
      fun k₁ hk₁ k₂ hk₂ ↦ by_contra fun hne ↦ by
        have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
        have htri : |pt k₁ - pt k₂| ≤ |pt k₁ - s| + |pt k₂ - s| := by
          rw [show pt k₁ - pt k₂ = (pt k₁ - s) - (pt k₂ - s) by ring]; exact abs_sub _ _
        linarith [hsep k₁ k₂ hne]).trans (by simp [N]))
  obtain ⟨k, hk_range, hk_not_bad⟩ :=
    (Finset.not_subset (s := Finset.range (N + 1)) (t := bad)).mp fun hsub ↦ by
      have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
  have hk_lt : k < N + 1 := Finset.mem_range.mp hk_range; have hpt_gt : a < pt k := by
    dsimp only [pt]; linarith [show 0 < ((k : ℝ) + 1) * (b - a) / ((N : ℝ) + 2) by positivity]
  have hpt_lt : pt k < b := by
    dsimp only [pt]; have hk_le : ((k : ℝ) + 1) ≤ (N : ℝ) + 1 := by exact_mod_cast hk_lt
    have hfrac : ((k : ℝ) + 1) / ((N : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    rw [show ((k : ℝ) + 1) * (b - a) / ((N : ℝ) + 2) =
      (((k : ℝ) + 1) / ((N : ℝ) + 2)) * (b - a) by ring]; nlinarith [sub_pos.mpr hab]
  refine ⟨pt k, ⟨hpt_gt, hpt_lt⟩, fun s hs ↦ by_contra fun hlt ↦
    hk_not_bad (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hk_range, not_le.mp hlt⟩⟩)⟩

/-- Upper bound on the partial harmonic sum $\sum_{k=0}^{n-1} (k + 1)^{-1} \le 1 + \log n$. -/
theorem harmonic_sum_le (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]; rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hstep : ((m : ℝ) + 1)⁻¹ ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
        rw [← Real.log_div (by positivity) hm_pos.ne']
        have := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < ((m : ℝ) + 1) / (m : ℝ))
        have : 1 - (((m : ℝ) + 1) / (m : ℝ))⁻¹ = ((m : ℝ) + 1)⁻¹ := by field_simp [hm_pos.ne']; ring
        linarith
      push_cast at hstep ⊢; linarith

/-- Nonvanishing of `littlewoodFn X z` for `2 < z.re` when `2560000 ≤ X`. -/
theorem littlewoodFn_ne_zero_of_two_lt_re {X : ℕ} (hX : 2560000 ≤ X) {z : ℂ} (hz : 2 < z.re) :
    littlewoodFn X z ≠ 0 :=
  norm_pos_iff.mp (by linarith [(norm_littlewoodFn_sub_one_le hX hz.le).2.1])

/-- Zero multiplicity comparison `zetaZeroOrder ρ ≤ analyticOrderNatAt (littlewoodFn X) ρ` in
`upperStripSet`. -/
theorem zetaZeroOrder_le_analyticOrderNatAt_littlewoodFn {X : ℕ} (hX : 2560000 ≤ X)
    {ρ : ℂ} (hρ_re : 1 / 16 < ρ.re) (hρ_im : 8 < ρ.im) :
    zetaZeroOrder ρ ≤ analyticOrderNatAt (littlewoodFn X) ρ := by
  have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_im] at hρ_im; linarith
  have hζ_an : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ1
  set g : ℂ → ℂ := fun z ↦ mollifierDirichlet X z * (2 - riemannZeta z * mollifierDirichlet X z)
  have hg_an_on : AnalyticOnNhd ℂ g upperStripSet := fun z hz ↦
    (analyticAt_mollifierDirichlet_local X z).mul (analyticAt_const.sub
      ((analyticOn_riemannZeta z fun h ↦ by subst h; have := (mem_upperStripSet.mp hz).2; norm_num
        at this).mul (analyticAt_mollifierDirichlet_local X z)))
  have hg_ne_top : analyticOrderAt g ρ ≠ ⊤ := fun htop ↦ by
    set c₀ : ℂ := (2 : ℂ) + (10 : ℂ) * I
    have hgc₀ : g c₀ = 0 := hg_an_on.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isConnected_upperStripSet.isPreconnected (mem_upperStripSet.mpr ⟨hρ_re, hρ_im⟩)
      ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently
      (mem_upperStripSet.mpr (by simp [c₀]; norm_num))
    have hlo := (norm_littlewoodFn_sub_one_le hX (by simp [c₀] : (2 : ℝ) ≤ c₀.re)).2.1
    rw [littlewoodFn_def, show 1 - (1 - riemannZeta c₀ * mollifierDirichlet X c₀) ^ 2 =
      riemannZeta c₀ * g c₀ by dsimp only [g]; ring, hgc₀, mul_zero, norm_zero] at hlo
    norm_num at hlo
  have hζ₁_ev : riemannZeta₁ =ᶠ[𝓝 ρ] (fun z ↦ z - 1) * riemannZeta := by
    filter_upwards [isOpen_ne.mem_nhds hρ1] with z hz; dsimp only [Pi.mul_apply]
    rw [riemannZeta_eq_inv_sub_mul hz, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz), one_mul]
  have hfact : littlewoodFn X = riemannZeta * g := by
    ext z; simp only [Pi.mul_apply, littlewoodFn_def, g]; ring
  have hlin_an : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) ρ := (differentiable_id.sub_const 1).analyticAt ρ
  dsimp only [analyticOrderNatAt]
  rw [hfact, analyticOrderAt_mul hζ_an (hg_an_on ρ ⟨hρ_re, hρ_im⟩), ← (by
      rw [analyticOrderAt_congr hζ₁_ev, analyticOrderAt_mul hlin_an hζ_an,
        hlin_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hρ1), zero_add] :
      analyticOrderAt riemannZeta₁ ρ = analyticOrderAt riemannZeta ρ),
    ENat.toNat_add (analyticOrderAt_riemannZeta₁_ne_top ρ) hg_ne_top]
  exact Nat.le_add_right _ _

/-- Universal bound `|(Complex.log z₂ - Complex.log z₁).im| ≤ 2 * π`. -/
theorem log_im_sub_log_im_abs_le (z₁ z₂ : ℂ) :
    |(Complex.log z₂ - Complex.log z₁).im| ≤ 2 * π := by
  simp only [sub_im]; rw [abs_le]; constructor <;> linarith
    [Complex.neg_pi_lt_log_im z₁, Complex.log_im_le_pi z₁,
     Complex.neg_pi_lt_log_im z₂, Complex.log_im_le_pi z₂]

/-- Imaginary-part increment of `Complex.log` along a horizontal segment in the right half-plane
`1 ≤ a ≤ b` at nonzero height `Δ`. -/
theorem log_re_add_im_sub_im_abs_le {a b Δ : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hΔ : Δ ≠ 0) :
    |(Complex.log ((b : ℂ) + (Δ : ℂ) * I) - Complex.log ((a : ℂ) + (Δ : ℂ) * I)).im| ≤
      (b - a) / |Δ| := by
  have hslit : ∀ u : ℝ, a ≤ u → (u : ℂ) + (Δ : ℂ) * I ∈ Complex.slitPlane := fun u hu ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ ↦ Complex.log ((x : ℂ) + (Δ : ℂ) * I))
      (((u : ℂ) + (Δ : ℂ) * I)⁻¹) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu; have hd := (Complex.hasDerivAt_log (hslit u hu.1)).scomp u
      ((Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((Δ : ℂ) * I))
    dsimp only [Function.comp_def] at hd; simpa using hd
  have hcont : ContinuousOn (fun u : ℝ ↦ ((u : ℂ) + (Δ : ℂ) * I)⁻¹) (Set.uIcc a b) := fun u hu ↦
    ((Complex.continuous_ofReal.add continuous_const).continuousAt.inv₀
      (Complex.slitPlane_ne_zero (hslit u ((Set.uIcc_of_le hab) ▸ hu).1))).continuousWithinAt
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  refine (Complex.abs_im_le_norm _).trans
    ((intervalIntegral.norm_integral_le_integral_norm hab).trans
      ((intervalIntegral.integral_mono_on hab hcont.intervalIntegrable.norm
        (continuous_const.intervalIntegrable _ _) fun u hu ↦ ?_).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv])))
  rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr (Complex.slitPlane_ne_zero
    (hslit u (by linarith [hu.1])))) (abs_pos.mpr hΔ)]
  simpa using Complex.abs_im_le_norm ((u : ℂ) + (Δ : ℂ) * I)

private lemma blaschke_log_norm_bounds {σ₀ δ y : ℝ} {ρ : ℂ}
    (hσ₀ : 1 / 2 ≤ σ₀) (hσ₀_hi : σ₀ ≤ 1) (hρ_lo : σ₀ + δ / 2 ≤ ρ.re) (hρ_hi : ρ.re < 2)
    (hδ : 0 < δ) (hδ_hi : δ ≤ 1) : let z : ℂ := (2 : ℂ) + (y : ℂ) * I
    let reflρ : ℂ := ((2 * σ₀ - ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * I
    0 ≤ Real.log (‖z - reflρ‖ / ‖z - ρ‖) ∧
      (|y - ρ.im| ≤ 1 → δ / 8 ≤ Real.log (‖z - reflρ‖ / ‖z - ρ‖)) := by
  intro z reflρ; set a : ℝ := 2 - ρ.re; set b : ℝ := 2 - 2 * σ₀ + ρ.re
  have hsq1 : ‖z - ρ‖ ^ 2 = a ^ 2 + (y - ρ.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, a]; ring
  have hsq2 : ‖z - reflρ‖ ^ 2 = b ^ 2 + (y - ρ.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, reflρ, b]; ring
  have hdiff_sq : 2 * δ ≤ ‖z - reflρ‖ ^ 2 - ‖z - ρ‖ ^ 2 := by
    rw [hsq1, hsq2, show b ^ 2 + (y - ρ.im) ^ 2 - (a ^ 2 + (y - ρ.im) ^ 2) =
      (b - a) * (b + a) by ring]; dsimp only [a, b]; nlinarith
  have hnorm_pos : 0 < ‖z - ρ‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, norm_zero] at hsq1; dsimp only [a] at hsq1; nlinarith [sq_nonneg (y - ρ.im)]
  refine ⟨Real.log_nonneg ((one_le_div hnorm_pos).mpr
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith))), fun hy ↦ ?_⟩
  have hy1 : (y - ρ.im) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (y - ρ.im)]
  have hnorm_sq_le : ‖z - ρ‖ ^ 2 ≤ 4 := by dsimp only [a] at *; nlinarith
  have hrat_sq : 1 + δ / 2 ≤ (‖z - reflρ‖ / ‖z - ρ‖) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hnorm_pos)]; nlinarith
  have hlog_sq : δ / 4 ≤ Real.log ((‖z - reflρ‖ / ‖z - ρ‖) ^ 2) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + δ / 2)
    have h2 : δ / 4 ≤ 1 - (1 + δ / 2)⁻¹ := by
      rw [show 1 - (1 + δ / 2)⁻¹ = (δ / 2) / (1 + δ / 2) by field_simp; ring,
        div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    linarith [Real.log_le_log (by linarith) hrat_sq]
  rw [Real.log_pow] at hlog_sq; push_cast at hlog_sq; linarith

/-- Logarithmic derivative of `w ↦ (w - c) ^ n` at `z ≠ c`. -/
theorem logDeriv_pow_sub_const (c z : ℂ) (n : ℕ) (hzc : z ≠ c) :
    logDeriv (fun w : ℂ ↦ (w - c) ^ n) z = (n : ℂ) / (z - c) := by
  induction n with
  | zero => simp [logDeriv_apply]
  | succ k ih =>
    rw [show (fun w : ℂ ↦ (w - c) ^ (k + 1)) = (fun w : ℂ ↦ w - c) * (fun w : ℂ ↦ (w - c) ^ k) by
        ext w; simp [pow_succ'],
      logDeriv_mul (f := fun w : ℂ ↦ w - c) (g := fun w : ℂ ↦ (w - c) ^ k) z
        (sub_ne_zero.mpr hzc) (pow_ne_zero k (sub_ne_zero.mpr hzc))
        (differentiable_id.sub_const c).differentiableAt
        ((differentiable_id.sub_const c).pow k).differentiableAt,
      ih, (by simp [logDeriv_apply] : logDeriv (fun w : ℂ ↦ w - c) z = 1 / (z - c))]
    rw [← add_div]; push_cast; ring

/-- Telescoping bound $\sum_{k=0}^{N-1} ((k + 1)(k + 2))^{-1} \le 1$. -/
theorem sum_inv_mul_succ_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ ≤ 1 := by
  have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ =
      1 - ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    induction m with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih, show (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ =
        ((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 2)⁻¹ by field_simp; ring, Nat.cast_add, Nat.cast_one]; ring
  rw [htel]; linarith [show (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ by positivity]

/-- Logarithmic-derivative decomposition when `F(w) * ∏ A = (∏ B) * q(w)` near `z`. -/
theorem logDeriv_mul_prod_eq {F q : ℂ → ℂ} {A B : Finset ℂ} {g : ℂ → ℂ} {m : ℂ → ℕ}
    {z : ℂ} (hFz : F z ≠ 0) (hqz : q z ≠ 0) (hFd : DifferentiableAt ℂ F z)
    (hqd : DifferentiableAt ℂ q z) (hAz : ∀ ρ ∈ A, z ≠ ρ) (hBz : ∀ ρ ∈ B, z ≠ g ρ)
    (hev : (fun w : ℂ ↦ F w * ∏ ρ ∈ A, (w - ρ) ^ m ρ) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ (∏ ρ ∈ B, (w - g ρ) ^ m ρ) * q w)) :
    logDeriv F z = logDeriv q z + (∑ ρ ∈ B, logDeriv (fun w : ℂ ↦ (w - g ρ) ^ m ρ) z) -
      ∑ ρ ∈ A, logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) z := by
  have hpA : ∀ ρ ∈ A, (z - ρ) ^ m ρ ≠ 0 :=
    fun ρ hρ ↦ pow_ne_zero (m ρ) (sub_ne_zero.mpr (hAz ρ hρ))
  have hpB : ∀ ρ ∈ B, (z - g ρ) ^ m ρ ≠ 0 :=
    fun ρ hρ ↦ pow_ne_zero (m ρ) (sub_ne_zero.mpr (hBz ρ hρ))
  have hld : logDeriv (fun w ↦ F w * ∏ ρ ∈ A, (w - ρ) ^ m ρ) z =
      logDeriv (fun w ↦ (∏ ρ ∈ B, (w - g ρ) ^ m ρ) * q w) z := by
    simp only [logDeriv_apply]; rw [hev.deriv_eq]; congr 1; exact hev.self_of_nhds
  have h1 := logDeriv_mul z hFz (Finset.prod_ne_zero_iff.mpr hpA) hFd
    ((Differentiable.fun_finsetProd
      fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _).differentiableAt)
  have h2 := logDeriv_mul z (Finset.prod_ne_zero_iff.mpr hpB) hqz ((Differentiable.fun_finsetProd
    fun ρ _ ↦ (differentiable_id.sub_const (g ρ)).pow _).differentiableAt) hqd
  have hA := logDeriv_fun_prod (s := A) (f := fun ρ w ↦ (w - ρ) ^ m ρ) (x := z) hpA
    fun ρ _ ↦ ((differentiable_id.sub_const ρ).pow (m ρ)).differentiableAt
  have hB := logDeriv_fun_prod (s := B) (f := fun ρ w ↦ (w - g ρ) ^ m ρ) (x := z) hpB
    fun ρ _ ↦ ((differentiable_id.sub_const (g ρ)).pow (m ρ)).differentiableAt
  have hld' := h1.symm.trans (hld.trans h2); dsimp only [Pi.mul_apply, Pi.pow_apply, id_eq] at hld'
  rw [hA, hB] at hld'; linear_combination hld'

/-- Interval integrability of the vertical logarithmic derivative of `(z - w) ^ n` on
`Re(z) = 2`. -/
theorem intervalIntegrable_logDeriv_pow_sub_vert (a b : ℝ) (w : ℂ) (hw : w.re < 2)
    (n : ℕ) : IntervalIntegrable
      (fun y : ℝ ↦ logDeriv (fun z : ℂ ↦ (z - w) ^ n) ((2 : ℂ) + (y : ℂ) * I) * I) volume a b :=
  (show (fun y : ℝ ↦ logDeriv (fun z : ℂ ↦ (z - w) ^ n) ((2 : ℂ) + (y : ℂ) * I) * I) =
    (fun y : ℝ ↦ ((n : ℂ) * I) / ((2 : ℂ) + (y : ℂ) * I - w)) by ext y; rw [logDeriv_pow_sub_const
      w _ n (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)]; ring) ▸
    (continuous_const.div (by fun_prop) fun y h ↦ by
      have := congrArg Complex.re (sub_eq_zero.mp h); simp at this; linarith).intervalIntegrable _ _

/-- Exact evaluation of the vertical integral of the logarithmic derivative of `(z - w) ^ n` on
`Re(z) = 2`. -/
theorem integral_logDeriv_pow_sub_vert (T₁ T₂ : ℝ) (w : ℂ)
    (hw : w.re < 2) (n : ℕ) :
    ∫ y : ℝ in T₁..T₂, logDeriv (fun z : ℂ ↦ (z - w) ^ n) ((2 : ℂ) + (y : ℂ) * I) * I =
      (n : ℂ) * (Complex.log ((2 : ℂ) + (T₂ : ℂ) * I - w) -
        Complex.log ((2 : ℂ) + (T₁ : ℂ) * I - w)) := by
  have hd : ∀ y ∈ Set.uIcc T₁ T₂,
      HasDerivAt (fun t : ℝ ↦ (n : ℂ) * Complex.log ((2 : ℂ) + (t : ℂ) * I - w))
        (logDeriv (fun z : ℂ ↦ (z - w) ^ n) ((2 : ℂ) + (y : ℂ) * I) * I) y := fun y _ ↦ by
    have hcomp := ((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr
      (Or.inl (by simp; linarith)))).scomp y
      ((((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (2 : ℂ)).sub_const w)
      ).const_mul (n : ℂ)
    dsimp only [Function.comp_def, Complex.ofRealCLM_apply] at hcomp; convert hcomp using 1
    rw [logDeriv_pow_sub_const w _ n
      (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)]
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_logDeriv_pow_sub_vert T₁ T₂ w hw n)]; ring

/-- Uniform bound `≤ 2 * π` on the imaginary part of the vertical logarithmic-derivative integral of
`littlewoodFn X` along `Re(z) = 2`. -/
theorem integral_logDeriv_littlewoodFn_vert_im_abs_le {X : ℕ} (hX : 2560000 ≤ X)
    (T₁ T₂ : ℝ) :
    |(∫ y : ℝ in T₁..T₂, logDeriv (littlewoodFn X) ((2 : ℂ) + (y : ℂ) * I) * I).im| ≤ 2 * π := by
  have han : ∀ y : ℝ, AnalyticAt ℂ (littlewoodFn X) ((2 : ℂ) + (y : ℂ) * I) := fun y ↦
    analyticAt_littlewoodFn X fun h ↦ by have := congrArg Complex.re h; simp at this
  have hd : ∀ y ∈ Set.uIcc T₁ T₂,
      HasDerivAt (fun t : ℝ ↦ Complex.log (littlewoodFn X ((2 : ℂ) + (t : ℂ) * I)))
        (logDeriv (littlewoodFn X) ((2 : ℂ) + (y : ℂ) * I) * I) y := fun y _ ↦ by
    have hslit : littlewoodFn X ((2 : ℂ) + (y : ℂ) * I) ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      have hre := (Complex.abs_re_le_norm (littlewoodFn X ((2 : ℂ) + (y : ℂ) * I) - 1)).trans
        (norm_littlewoodFn_sub_one_le hX (by simp)).1
      simp only [sub_re, one_re] at hre; linarith [(abs_le.mp hre).1]
    have hcomp := (Complex.hasDerivAt_log hslit).scomp y ((han y).differentiableAt.hasDerivAt.scomp
      y (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (2 : ℂ)))
    dsimp only [Function.comp_def, Complex.ofRealCLM_apply] at hcomp
    convert hcomp using 1; rw [logDeriv_apply]; simp; ring
  have hint : IntervalIntegrable
      (fun y : ℝ ↦ logDeriv (littlewoodFn X) ((2 : ℂ) + (y : ℂ) * I) * I) volume T₁ T₂ := by
    simp only [logDeriv_apply]
    exact (((continuous_iff_continuousAt.mpr fun y ↦ (han y).deriv.continuousAt.comp
      (f := fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * I) (by fun_prop)).div (continuous_iff_continuousAt.mpr
      fun y ↦ (han y).continuousAt.comp (f := fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * I) (by fun_prop))
      fun y ↦ norm_pos_iff.mp (by dsimp only [Function.comp_apply]; linarith
        [(norm_littlewoodFn_sub_one_le hX (s := (2 : ℂ) + (y : ℂ) * I) (by simp)).2.1])).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; exact log_im_sub_log_im_abs_le _ _

private lemma intervalIntegrable_div_horiz (a b t₀ : ℝ) (c w : ℂ)
    (hw : w.im ≠ t₀ ∨ ∀ u ∈ Set.uIcc a b, w.re < u) :
    IntervalIntegrable (fun u : ℝ ↦ c / ((u : ℂ) + (t₀ : ℂ) * I - w)) volume a b :=
  (continuousOn_const.div (by fun_prop) fun u hu h ↦ by
    have h0 := sub_eq_zero.mp h; rcases hw with him | hre
    · exact him (by have := congrArg Complex.im h0; simp at this; linarith)
    · exact (hre u hu).ne
        (by have := congrArg Complex.re h0; simp at this; linarith)).intervalIntegrable

private lemma intervalIntegrable_logDeriv_pow_sub_horiz (a b t₀ : ℝ) (w : ℂ)
    (hw : w.im ≠ t₀ ∨ ∀ u ∈ Set.uIcc a b, w.re < u) (n : ℕ) : IntervalIntegrable
      (fun u : ℝ ↦ logDeriv (fun z : ℂ ↦ (z - w) ^ n) ((u : ℂ) + (t₀ : ℂ) * I)) volume a b :=
  (intervalIntegrable_div_horiz a b t₀ (n : ℂ) w hw).congr fun u hu ↦
    (logDeriv_pow_sub_const w _ n fun h ↦ by
      rcases hw with him | hre
      · exact him (by have := congrArg Complex.im h; simp at this; linarith)
      · exact (hre u (Set.uIoc_subset_uIcc hu)).ne
          (by have := congrArg Complex.re h; simp at this; linarith)).symm

private lemma integral_logDeriv_pow_sub_horiz_im_abs_le {x t₀ : ℝ} (hx : x ≤ 2) (w : ℂ)
    (hw : w.im ≠ t₀ ∨ w.re < x) (n : ℕ) :
    |(∫ u : ℝ in x..2,
      logDeriv (fun z : ℂ ↦ (z - w) ^ n) ((u : ℂ) + (t₀ : ℂ) * I)).im| ≤ 8 * (n : ℝ) := by
  have hd : ∀ u ∈ Set.uIcc x 2,
      HasDerivAt (fun s : ℝ ↦ (n : ℂ) * Complex.log ((s : ℂ) + (t₀ : ℂ) * I - w))
        (logDeriv (fun z : ℂ ↦ (z - w) ^ n) ((u : ℂ) + (t₀ : ℂ) * I)) u := fun u hu ↦ by
    have hu' := (Set.uIcc_of_le hx) ▸ hu
    have hslit : (u : ℂ) + (t₀ : ℂ) * I - w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (by
      rcases hw with him | hre
      · exact Or.inr fun h ↦ him (by simp at h; linarith)
      · exact Or.inl (by simp; linarith [hu'.1]))
    have hcomp := ((Complex.hasDerivAt_log hslit).scomp u
      (((Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((t₀ : ℂ) * I)).sub_const w)
      ).const_mul (n : ℂ)
    dsimp only [Function.comp_def, Complex.ofRealCLM_apply] at hcomp; convert hcomp using 1
    rw [logDeriv_pow_sub_const w _ n (sub_ne_zero.mp (Complex.slitPlane_ne_zero hslit))]; simp; ring
  have hw_uIcc : w.im ≠ t₀ ∨ ∀ u ∈ Set.uIcc x 2, w.re < u :=
    hw.imp_right fun h u hu ↦ lt_of_lt_of_le h ((Set.uIcc_of_le hx) ▸ hu).1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_logDeriv_pow_sub_horiz x 2 t₀ w hw_uIcc n), ← mul_sub]
  push_cast; simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
    abs_mul, Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left ((log_im_sub_log_im_abs_le _ _).trans
    (show 2 * π ≤ 8 by linarith [Real.pi_le_four])) (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)

/-- Vertical derivative of a holomorphic logarithm branch `L` of `F` on an open set `U`. -/
theorem hasDerivAt_exp_comp_vert {U : Set ℂ} (hU : IsOpen U) {F L : ℂ → ℂ}
    (hLd : DifferentiableOn ℂ L U) (hLeq : Set.EqOn (Complex.exp ∘ L) F U) {x y : ℝ}
    (hz : (x : ℂ) + (y : ℂ) * I ∈ U) : HasDerivAt (fun t : ℝ ↦ L ((x : ℂ) + (t : ℂ) * I))
      (logDeriv F ((x : ℂ) + (y : ℂ) * I) * I) y := by
  simpa [Function.comp_def, TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp hU hLd hLeq hz, mul_comm I]
    using ((hLd _ hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt.scomp y
      (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ))

private lemma hasDerivAt_exp_comp_horiz {U : Set ℂ} (hU : IsOpen U) {F L : ℂ → ℂ}
    (hLd : DifferentiableOn ℂ L U) (hLeq : Set.EqOn (Complex.exp ∘ L) F U) {u t₀ : ℝ}
    (hz : (u : ℂ) + (t₀ : ℂ) * I ∈ U) : HasDerivAt (fun s : ℝ ↦ L ((s : ℂ) + (t₀ : ℂ) * I))
      (logDeriv F ((u : ℂ) + (t₀ : ℂ) * I)) u := by
  simpa [Function.comp_def, TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp hU hLd hLeq hz] using
    ((hLd _ hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt.scomp u
      ((Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((t₀ : ℂ) * I))

/-- Finite zero set of `littlewoodFn X` inside the closed disc `closedBall (2 + t₀ * I) (7 / 4)`. -/
theorem disc_zeros_ball {X : ℕ} (hX : 2560000 ≤ X) (t₀ : ℝ) (ht₀ : 10 ≤ t₀) :
    ∃ Z : Finset ℂ, (∀ z ∈ Z, z ∈ closedBall ((2 : ℂ) + (t₀ : ℂ) * I) (7 / 4) ∧
        littlewoodFn X z = 0) ∧
      (∀ z ∈ closedBall ((2 : ℂ) + (t₀ : ℂ) * I) (7 / 4), littlewoodFn X z = 0 → z ∈ Z) :=
  exists_finset_zeros_closedBall isConnected_upperStripSet (analyticOnNhd_littlewoodFn_upperStrip X)
    (c := (2 : ℂ) + (t₀ : ℂ) * I) (mem_upperStripSet.mpr ⟨by simp; norm_num, by simp; linarith⟩)
    (norm_pos_iff.mp (by
      linarith [(norm_littlewoodFn_sub_one_le hX (s := (2 : ℂ) + (t₀ : ℂ) * I) (by simp)).2.1]))
    (R := 7 / 4) fun z hz ↦ ⟨by linarith [(abs_le.mp (abs_re_im_sub_add_mul_I
      (mem_closedBall.mp hz)).1).1], by linarith [(abs_le.mp (abs_re_im_sub_add_mul_I
      (mem_closedBall.mp hz)).2).1]⟩

/-- Inclusion of `[1 / 2, 2] × [t₀ - 7 / 8, t₀ + 7 / 8]` into `closedBall (2 + t₀ * I) (7 / 4)`. -/
theorem mem_disc_box_closedBall (t₀ : ℝ) (z : ℂ) (h1 : 1 / 2 ≤ z.re) (h2 : z.re ≤ 2)
    (him : |z.im - t₀| ≤ 7 / 8) : z ∈ closedBall ((2 : ℂ) + (t₀ : ℂ) * I) (7 / 4) := by
  rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
    Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero, sub_im, add_im, im_ofNat, mul_im, zero_add]
  have : (z.re - 2) * (z.re - 2) ≤ 9 / 4 ∧ (z.im - t₀) * (z.im - t₀) ≤ 49 / 64 :=
    ⟨by nlinarith, by nlinarith [abs_le.mp him]⟩; norm_num at *; linarith

/-- Lower bound `δ / 8 ≤ ∫_{T₁}^{T₂} log (‖2 + i y - refl ρ‖ / ‖2 + i y - ρ‖) dy` for each
interior zero `ρ`. -/
theorem blaschke_rect_integral_ge {σ₀ T₁ T₂ δ : ℝ} {ρ : ℂ}
    (hσ₀_lo : 1 / 2 < σ₀) (hσ₀_hi : σ₀ < 1) (hσ₀_re : σ₀ + δ / 2 ≤ ρ.re) (hρ_re : ρ.re < 2)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hT₁_lo : T₁ < 11) (hT₂_hi : 13 ≤ T₂) (hρ_im1 : T₁ < ρ.im) (hρ_im2 : ρ.im < T₂) :
    δ / 8 ≤ ∫ y : ℝ in T₁..T₂,
      Real.log (‖((2 : ℂ) + (y : ℂ) * I) - ((2 * σ₀ - ρ.re : ℝ) + (ρ.im : ℂ) * I)‖ /
        ‖((2 : ℂ) + (y : ℂ) * I) - ρ‖) := by
  let pt2 : ℝ → ℂ := fun y ↦ (2 : ℂ) + (y : ℂ) * I
  let reflρ : ℂ := ((2 * σ₀ - ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * I
  let bl : ℝ → ℝ := fun y ↦ Real.log (‖pt2 y - reflρ‖ / ‖pt2 y - ρ‖)
  have hne1 (y : ℝ) : ‖pt2 y - ρ‖ ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    have := congrArg Complex.re h; simp [pt2] at this; linarith)).ne'
  have hne2 (y : ℝ) : ‖pt2 y - reflρ‖ ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    have := congrArg Complex.re h; simp [pt2, reflρ] at this; linarith)).ne'
  have hcont : Continuous bl := Continuous.log
    (Continuous.div (by dsimp only [pt2]; fun_prop) (by dsimp only [pt2]; fun_prop) hne1) fun y ↦
      (div_pos (lt_of_le_of_ne (norm_nonneg _) (hne2 y).symm)
        (lt_of_le_of_ne (norm_nonneg _) (hne1 y).symm)).ne'
  have hbd y := blaschke_log_norm_bounds (y := y) hσ₀_lo.le hσ₀_hi.le hσ₀_re hρ_re hδ_pos hδ_le1
  have hbd_on (a b : ℝ) (hab1 : 1 ≤ b - a) (ha_lo : ρ.im - 1 ≤ a) (hb_hi : b ≤ ρ.im + 1) :
      δ / 8 ≤ ∫ y : ℝ in a..b, bl y := by
    have hconst_le : δ / 8 ≤ ∫ _y : ℝ in a..b, (δ / 8 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact le_mul_of_one_le_left (by positivity) hab1
    exact hconst_le.trans (intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable a b) (hcont.intervalIntegrable a b) fun y hy ↦
        (hbd y).2 (by rw [abs_le]; constructor <;> linarith [hy.1, hy.2, ha_lo, hb_hi]))
  have hint_sub (a b : ℝ) (hca : T₁ ≤ a) (hab : a ≤ b) (hbT₂ : b ≤ T₂) :
      ∫ y : ℝ in a..b, bl y ≤ ∫ y : ℝ in T₁..T₂, bl y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable T₁ a)
      (hcont.intervalIntegrable a T₂), ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b T₂)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hca fun y _ ↦ (hbd y).1,
      intervalIntegral.integral_nonneg (μ := volume) hbT₂ fun y _ ↦ (hbd y).1]
  change δ / 8 ≤ ∫ y : ℝ in T₁..T₂, bl y
  rcases le_total (T₁ + 1) ρ.im with hcase | hcase
  · exact (hbd_on (ρ.im - 1) ρ.im (by linarith) (le_refl _) (by linarith)).trans
      (hint_sub (ρ.im - 1) ρ.im (by linarith) (by linarith) hρ_im2.le)
  · exact (hbd_on ρ.im (ρ.im + 1) (by linarith) (by linarith) (le_refl _)).trans
      (hint_sub ρ.im (ρ.im + 1) hρ_im1.le (by linarith) (by linarith))

/-- Bucketed tail bound summing `analyticOrderNatAt (littlewoodFn X) ρ * f ⌊|t₀ - ρ.im|⌋₊` over
unit vertical slices around `t₀`. -/
theorem blaschke_bucket_sum_le {X : ℕ} (hX_ge : 2560000 ≤ X) {T C_J : ℝ}
    (hT : Real.exp 34 ≤ T) (hXT : (X : ℝ) ≤ T)
    (hJ : ∀ (T : ℝ) (X : ℕ) (t₀ : ℝ), Real.exp 34 ≤ T → 2560000 ≤ X → (X : ℝ) ≤ T →
      10 ≤ t₀ → t₀ ≤ T + 1 → let c : ℂ := (2 : ℂ) + (t₀ : ℂ) * I
      ∀ (Z_loc : Finset ℂ), (∀ z ∈ Z_loc, z ∈ closedBall c (7 / 4) ∧ littlewoodFn X z = 0) →
        (∀ z ∈ closedBall c (7 / 4), littlewoodFn X z = 0 → z ∈ Z_loc) →
        ((∑ z ∈ Z_loc, analyticOrderNatAt (littlewoodFn X) z : ℕ) : ℝ) ≤ C_J * Real.log T ∧
        ∃ q : ℂ → ℂ, AnalyticOnNhd ℂ q (ball c (7 / 4)) ∧ (∀ z ∈ ball c (7 / 4), q z ≠ 0) ∧
          (∀ z ∈ ball c (7 / 4), littlewoodFn X z =
            (∏ w ∈ Z_loc, (z - w) ^ analyticOrderNatAt (littlewoodFn X) w) * q z) ∧
          (∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
            ‖logDeriv q ((u : ℂ) + (t₀ : ℂ) * I)‖ ≤ C_J * Real.log T))
    {Z_K Z_R : Finset ℂ}
    (hZK_mem : ∀ z ∈ Z_K, littlewoodFn X z = 0 ∧ 1 / 2 ≤ z.re ∧ z.re ≤ 2 ∧
      9 + 1 / 8 ≤ z.im ∧ z.im ≤ T + 2)
    (hZR_mem : ∀ z ∈ Z_R, z ∈ Z_K ∧ z.im ≤ T)
    {t₀ : ℝ} (ht₀_lo : 10 ≤ t₀) (ht₀_hi : t₀ ≤ T) (S : Finset ℂ) (f : ℕ → ℝ)
    (hS_sub : S ⊆ Z_R) (hf_nn : ∀ k, 0 ≤ f k) :
    ∑ ρ ∈ S, (analyticOrderNatAt (littlewoodFn X) ρ : ℝ) * f (Nat.floor |t₀ - ρ.im|) ≤
      (2 * C_J * Real.log T) * ∑ k ∈ Finset.range (Nat.ceil T + 2), f k := by
  classical
  set m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt (littlewoodFn X) ρ
  have hbucket_le (k : ℕ) (_ : k ≤ Nat.ceil T + 1) :
      ((∑ ρ ∈ Z_R.filter (fun ρ ↦ Nat.floor |t₀ - ρ.im| = k), m ρ : ℕ) : ℝ) ≤
        2 * C_J * Real.log T := by
    set t_hi : ℝ := min T (t₀ + (k : ℝ) + 1 / 2); set t_lo : ℝ := max 10 (t₀ - (k : ℝ) - 1 / 2)
    obtain ⟨Z_hi, hZhi_mem, hZhi_all⟩ :=
      disc_zeros_ball hX_ge t_hi (le_min (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    obtain ⟨Z_lo, hZlo_mem, hZlo_all⟩ := disc_zeros_ball hX_ge t_lo (le_max_left _ _)
    have hsub_union : Z_R.filter (fun ρ ↦ Nat.floor |t₀ - ρ.im| = k) ⊆ Z_hi ∪ Z_lo := by
      intro ρ hρ; obtain ⟨hρR, hk_eq⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hzK, himT⟩ := hZR_mem ρ hρR
      obtain ⟨hfρ, hre1, hre2, him1, _⟩ := hZK_mem ρ hzK
      have hfl_lo : (k : ℝ) ≤ |t₀ - ρ.im| := hk_eq ▸ Nat.floor_le (abs_nonneg _)
      have hfl_hi : |t₀ - ρ.im| < (k : ℝ) + 1 := hk_eq ▸ Nat.lt_floor_add_one |t₀ - ρ.im|
      rcases le_total t₀ ρ.im with hle | hge
      · refine Finset.mem_union_left _ (hZhi_all ρ (mem_disc_box_closedBall _ ρ hre1 hre2 ?_) hfρ)
        rw [abs_of_nonpos (by linarith)] at hfl_lo hfl_hi; rw [abs_le]
        have h1 : t_hi ≤ t₀ + (k : ℝ) + 1 / 2 := min_le_right _ _
        have h2 : ρ.im - 7 / 8 ≤ t_hi := le_min (by linarith) (by linarith)
        exact ⟨by linarith, by linarith⟩
      · refine Finset.mem_union_right _ (hZlo_all ρ (mem_disc_box_closedBall _ ρ hre1 hre2 ?_) hfρ)
        rw [abs_of_nonneg (by linarith)] at hfl_lo hfl_hi; rw [abs_le]
        have h1 : t_lo ≤ ρ.im + 7 / 8 := max_le (by linarith) (by linarith)
        have h2 : t₀ - (k : ℝ) - 1 / 2 ≤ t_lo := le_max_right _ _
        exact ⟨by linarith, by linarith⟩
    have hsum1 := (hJ T X t_hi hT hX_ge hXT
      (le_min (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      ((min_le_left _ _).trans (by linarith)) Z_hi hZhi_mem hZhi_all).1
    have hsum2 := (hJ T X t_lo hT hX_ge hXT (le_max_left _ _)
      (max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])) Z_lo hZlo_mem hZlo_all).1
    have htot_m : ((∑ ρ ∈ Z_R.filter (fun ρ ↦ Nat.floor |t₀ - ρ.im| = k), m ρ : ℕ) : ℝ) ≤
        ((∑ ρ ∈ Z_hi, m ρ : ℕ) : ℝ) + ((∑ ρ ∈ Z_lo, m ρ : ℕ) : ℝ) := by
      exact_mod_cast (Finset.sum_le_sum_of_subset hsub_union).trans
        (by linarith [Finset.sum_union_inter (s₁ := Z_hi) (s₂ := Z_lo) (f := m),
          Nat.zero_le (∑ ρ ∈ Z_hi ∩ Z_lo, m ρ)])
    dsimp only [m] at htot_m; linarith
  have hmaps (ρ : ℂ) (hρ : ρ ∈ Z_R) : Nat.floor |t₀ - ρ.im| ∈ Finset.range (Nat.ceil T + 2) := by
    obtain ⟨_, _, _, him1, him2⟩ := hZK_mem ρ (hZR_mem ρ hρ).1
    have hfl := (Nat.floor_le_ceil |t₀ - ρ.im|).trans
      (Nat.ceil_mono (b := T) (by rw [abs_le]; constructor <;> linarith))
    exact Finset.mem_range.mpr (by omega)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun ρ _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hf_nn _)).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.sum_congr rfl fun ρ hρ ↦ by rw [(Finset.mem_filter.mp hρ).2], ← Finset.sum_mul,
    ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (hbucket_le k (by have := Finset.mem_range.mp hk; omega))
    (hf_nn k)

private lemma sum_inter_add_sum_sdiff {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s t : Finset α) (f : α → M) :
    (∑ x ∈ s ∩ t, f x) + ∑ x ∈ s \ t, f x = ∑ x ∈ s, f x := by
  rw [show s ∩ t = s.filter (· ∈ t) by ext; simp,
    show s \ t = s.filter (· ∉ t) by ext; simp]
  exact Finset.sum_filter_add_sum_filter_not s (· ∈ t) f

/-- Interval integrability of a pointwise finite sum of interval-integrable functions. -/
theorem intervalIntegrable_finsetSum_apply {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b := by
  rw [show (fun u ↦ ∑ i ∈ s, f i u) = ∑ i ∈ s, f i by ext u; simp]
  exact IntervalIntegrable.sum s h

/-- Bound on `|(L_B (x + t₀ * I) - L_B (2 + t₀ * I)).im|` along a horizontal segment avoiding all
zeros in `Z_K`. -/
theorem blaschke_horiz_segment_im_abs_le {X : ℕ} (hX_ge : 2560000 ≤ X)
    {T σ₀ T₁ T₂ ε C_J : ℝ} (hT : Real.exp 34 ≤ T) (hXT : (X : ℝ) ≤ T)
    (hσ₀_lo : 1 / 2 < σ₀) (hσ₀_hi : σ₀ < 1) (hT₁_lo : 10 < T₁) (hT₂_hi : T₂ < T)
    (hε_pos : 0 < ε) (hC_J : 0 < C_J)
    (hJ : ∀ (T : ℝ) (X : ℕ) (t₀ : ℝ), Real.exp 34 ≤ T → 2560000 ≤ X → (X : ℝ) ≤ T →
      10 ≤ t₀ → t₀ ≤ T + 1 → let c : ℂ := (2 : ℂ) + (t₀ : ℂ) * I
      ∀ (Z_loc : Finset ℂ), (∀ z ∈ Z_loc, z ∈ closedBall c (7 / 4) ∧ littlewoodFn X z = 0) →
        (∀ z ∈ closedBall c (7 / 4), littlewoodFn X z = 0 → z ∈ Z_loc) →
        ((∑ z ∈ Z_loc, analyticOrderNatAt (littlewoodFn X) z : ℕ) : ℝ) ≤ C_J * Real.log T ∧
        ∃ q : ℂ → ℂ, AnalyticOnNhd ℂ q (ball c (7 / 4)) ∧ (∀ z ∈ ball c (7 / 4), q z ≠ 0) ∧
          (∀ z ∈ ball c (7 / 4), littlewoodFn X z =
            (∏ w ∈ Z_loc, (z - w) ^ analyticOrderNatAt (littlewoodFn X) w) * q z) ∧
          (∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
            ‖logDeriv q ((u : ℂ) + (t₀ : ℂ) * I)‖ ≤ C_J * Real.log T))
    {Z_K Z_R Z_rect : Finset ℂ}
    (hZK_mem : ∀ z ∈ Z_K, littlewoodFn X z = 0 ∧ 1 / 2 ≤ z.re ∧ z.re ≤ 2 ∧
      9 + 1 / 8 ≤ z.im ∧ z.im ≤ T + 2)
    (hZK_all : ∀ z : ℂ, littlewoodFn X z = 0 → 1 / 2 ≤ z.re → z.re ≤ 2 →
      9 + 1 / 8 ≤ z.im → z.im ≤ T + 2 → z ∈ Z_K)
    (hZR_mem : ∀ z ∈ Z_R, z ∈ Z_K ∧ σ₀ < z.re ∧ 9 + 1 / 4 < z.im ∧ z.im ≤ T)
    (hZrect_sub : Z_rect ⊆ Z_R)
    {F_B L_B : ℂ → ℂ}
    (hFB_an : AnalyticOnNhd ℂ F_B
      {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε})
    (hFB_ne : ∀ z ∈ {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε},
      F_B z ≠ 0)
    (hLB_d : DifferentiableOn ℂ L_B
      {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε})
    (hLB_eq : Set.EqOn (Complex.exp ∘ L_B) F_B
      {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε})
    (hFB_prod_eq : ∀ z ∈ {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε},
      F_B z * (∏ ρ ∈ Z_rect, (z - ρ) ^ analyticOrderNatAt (littlewoodFn X) ρ) =
        (∏ ρ ∈ Z_rect, (z - (((2 * σ₀ - ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * I)) ^
          analyticOrderNatAt (littlewoodFn X) ρ) * littlewoodFn X z)
    {t₀ : ℝ} (ht₀_lo : T₁ ≤ t₀) (ht₀_hi : t₀ ≤ T₂) (ht₀_ne : ∀ ρ ∈ Z_K, ρ.im ≠ t₀)
    {x : ℝ} (hx : x ∈ Set.Icc σ₀ 2) :
    |(L_B ((x : ℂ) + (t₀ : ℂ) * I) - L_B ((2 : ℂ) + (t₀ : ℂ) * I)).im| ≤
      46 * C_J * Real.log T := by
  classical
  let pt : ℝ → ℝ → ℂ := fun x y ↦ (x : ℂ) + (y : ℂ) * I
  set m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt (littlewoodFn X) ρ
  let refl : ℂ → ℂ := fun ρ ↦ ((2 * σ₀ - ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * I
  set V_R : Set ℂ := {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε}
  have hVR_open : IsOpen V_R :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hf_an := analyticOnNhd_littlewoodFn_upperStrip X
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 34) hT
  have hlogT : 34 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 34) hT
  have hlogT1 : 1 ≤ Real.log T := by linarith
  have hT35 : (35 : ℝ) ≤ T := by linarith [Real.add_one_le_exp 34]
  have hσ₀_half : 1 / 2 ≤ σ₀ := hσ₀_lo.le
  have ht₀_10 : 10 ≤ t₀ := by linarith
  have ht₀_T : t₀ ≤ T := by linarith
  obtain ⟨Z_loc, hZloc_mem, hZloc_all⟩ := disc_zeros_ball hX_ge t₀ ht₀_10
  obtain ⟨hZloc_cnt, q_loc, hqloc_an, hqloc_ne, hf_loc_eq, hqloc_ld⟩ :=
    hJ T X t₀ hT hX_ge hXT ht₀_10 (by linarith) Z_loc hZloc_mem hZloc_all
  have hZloc_sep : ∀ w ∈ Z_loc, w.im ≠ t₀ ∨ w.re < σ₀ := fun w hw ↦ by
    by_cases hw_re : w.re < σ₀
    · exact Or.inr hw_re
    · refine Or.inl fun him_eq ↦ ht₀_ne w (hZK_all w (hZloc_mem w hw).2
        (by linarith [not_lt.mp hw_re]) (by_contra fun hgt ↦
          littlewoodFn_ne_zero_of_two_lt_re hX_ge (not_le.mp hgt) (hZloc_mem w hw).2)
        (by linarith) (by linarith)) him_eq
  have hu_ball (u : ℝ) (hu : u ∈ Set.Icc σ₀ 2) : pt u t₀ ∈ ball (pt 2 t₀) (7 / 4) := by
    rw [mem_ball, dist_eq_norm,
      show pt u t₀ - pt 2 t₀ = ((u - 2 : ℝ) : ℂ) by dsimp only [pt]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hu.2])]; linarith [hu.1]
  have hu_VR (u : ℝ) (hu : u ∈ Set.Icc σ₀ 2) : pt u t₀ ∈ V_R := by
    dsimp only [V_R, pt, Set.mem_ofPred_eq]; simp only [add_re, ofReal_re, mul_re, I_re,
      mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨by linarith [hu.1], by linarith [hu.2], by linarith, by linarith⟩
  have hderiv_x (u : ℝ) (hu : u ∈ Set.uIcc x 2) :=
    hasDerivAt_exp_comp_horiz hVR_open hLB_d hLB_eq
      (hu_VR u ⟨by linarith [hx.1, ((Set.uIcc_of_le hx.2) ▸ hu).1],
        ((Set.uIcc_of_le hx.2) ▸ hu).2⟩)
  have hne_z u ρ (hρ : ρ ∈ Z_R) (h : pt u t₀ = ρ) : False :=
    ht₀_ne ρ (hZR_mem ρ hρ).1 (by have := congrArg Complex.im h; simp [pt] at this; linarith)
  have hne_refl u ρ (hρ : ρ ∈ Z_R) (h : pt u t₀ = refl ρ) : False :=
    ht₀_ne ρ (hZR_mem ρ hρ).1 (by have := congrArg Complex.im h; simp [pt, refl] at this; linarith)
  have hne_loc u (hu : u ∈ Set.Icc σ₀ 2) ρ (hρ : ρ ∈ Z_loc) (h : pt u t₀ = ρ) : False := by
    rcases hZloc_sep ρ hρ with him | hre
    · exact him (by have := congrArg Complex.im h; simp [pt] at this; linarith)
    · exact absurd (by have := congrArg Complex.re h; simp [pt] at this; linarith : u = ρ.re)
        (by linarith [hu.1])
  have hld_x (u : ℝ) (hu : u ∈ Set.Icc σ₀ 2) :
      logDeriv F_B (pt u t₀) = logDeriv q_loc (pt u t₀) +
        (∑ ρ ∈ Z_rect ∩ Z_loc, logDeriv (fun w : ℂ ↦ (w - refl ρ) ^ m ρ) (pt u t₀)) +
        (∑ ρ ∈ Z_loc \ Z_rect, logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) (pt u t₀)) +
        (∑ ρ ∈ Z_rect \ Z_loc, (m ρ : ℂ) * (1 / (pt u t₀ - refl ρ) - 1 / (pt u t₀ - ρ))) := by
    set z : ℂ := pt u t₀; have hz_VR := hu_VR u hu; have hz_ball := hu_ball u hu
    have hz_re : z.re = u := by simp [z, pt]
    have hz_im : z.im = t₀ := by simp [z, pt]
    have hf_ne : littlewoodFn X z ≠ 0 := by
      rw [hf_loc_eq z hz_ball]; exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦
        pow_ne_zero _ (sub_ne_zero.mpr (hne_loc u hu ρ hρ))) (hqloc_ne z hz_ball)
    have hf_da : DifferentiableAt ℂ (littlewoodFn X) z := (hf_an z (mem_upperStripSet.mpr
      ⟨by linarith [hu.1, hz_re], by linarith [hz_im]⟩)).differentiableAt
    have h1 := logDeriv_mul_prod_eq (hFB_ne z hz_VR) hf_ne (hFB_an z hz_VR).differentiableAt
      hf_da (fun ρ hρ ↦ hne_z u ρ (hZrect_sub hρ))
      (fun ρ hρ ↦ hne_refl u ρ (hZrect_sub hρ))
      (by filter_upwards [hVR_open.mem_nhds hz_VR] with w hw using hFB_prod_eq w hw)
    have h2 := logDeriv_mul_prod_eq (A := ∅) (g := id) (m := m) hf_ne (hqloc_ne z hz_ball)
      hf_da (hqloc_an z hz_ball).differentiableAt (by simp)
      (fun ρ hρ ↦ hne_loc u hu ρ hρ)
      (by filter_upwards [isOpen_ball.mem_nhds hz_ball] with w hw
          simp only [Finset.prod_empty, mul_one, id_eq]; exact hf_loc_eq w hw)
    simp only [Finset.sum_empty, sub_zero, id_eq] at h2; rw [h2] at h1
    have hsum_loc : (∑ ρ ∈ Z_rect ∩ Z_loc, logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) z) +
        ∑ ρ ∈ Z_loc \ Z_rect, logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) z =
        ∑ ρ ∈ Z_loc, logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) z := by
      rw [Finset.inter_comm]
      exact sum_inter_add_sum_sdiff Z_loc Z_rect (fun ρ ↦ logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) z)
    rw [← sum_inter_add_sum_sdiff Z_rect Z_loc
        (fun ρ ↦ logDeriv (fun w : ℂ ↦ (w - refl ρ) ^ m ρ) z),
      ← sum_inter_add_sum_sdiff Z_rect Z_loc
        (fun ρ ↦ logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) z),
      ← hsum_loc] at h1
    have hdiff_s : (∑ ρ ∈ Z_rect \ Z_loc, logDeriv (fun w : ℂ ↦ (w - refl ρ) ^ m ρ) z) -
        (∑ ρ ∈ Z_rect \ Z_loc, logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) z) =
        ∑ ρ ∈ Z_rect \ Z_loc, (m ρ : ℂ) * (1 / (z - refl ρ) - 1 / (z - ρ)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      have hρR := hZrect_sub (Finset.mem_sdiff.mp hρ).1
      rw [logDeriv_pow_sub_const _ _ _ (hne_refl u ρ hρR),
        logDeriv_pow_sub_const _ _ _ (hne_z u ρ hρR), one_div, one_div]; ring
    rw [← hdiff_s]; linear_combination h1
  have hcont_pt : Continuous (fun s : ℝ ↦ pt s t₀) := by dsimp only [pt]; fun_prop
  have hq_cont : ContinuousOn (fun u : ℝ ↦ logDeriv q_loc (pt u t₀)) (Set.uIcc x 2) :=
    fun u hu ↦ by
      rw [Set.uIcc_of_le hx.2] at hu; have hz_ball := hu_ball u ⟨by linarith [hx.1, hu.1], hu.2⟩
      have hda := hqloc_an _ hz_ball
      exact ((hda.deriv.div hda (hqloc_ne _ hz_ball)).continuousAt.comp_of_eq
        hcont_pt.continuousAt rfl).continuousWithinAt
  have hq_int_bd : |(∫ u : ℝ in x..2, logDeriv q_loc (pt u t₀)).im| ≤ 2 * C_J * Real.log T :=
    (Complex.abs_im_le_norm _).trans ((intervalIntegral.norm_integral_le_integral_norm
      hx.2).trans ((intervalIntegral.integral_mono_on hx.2 hq_cont.intervalIntegrable.norm
        (continuous_const.intervalIntegrable _ _) fun u hu ↦ hqloc_ld u ⟨by linarith [hx.1,
          hσ₀_half, hu.1], hu.2⟩).trans (by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            nlinarith [hx.1, hσ₀_half, show 0 ≤ C_J * Real.log T by positivity])))
  have htail_x_bd : |(∑ ρ ∈ Z_rect \ Z_loc, (m ρ : ℂ) *
      ∫ u : ℝ in x..2, (1 / (pt u t₀ - refl ρ) - 1 / (pt u t₀ - ρ))).im| ≤
      36 * C_J * Real.log T := by
    let f_tail (k : ℕ) : ℝ := if k = 0 then 6 else 12 * ((k : ℝ) * ((k : ℝ) + 1))⁻¹
    have hterm_tail (ρ : ℂ) (hρ : ρ ∈ Z_rect \ Z_loc) :
        |(∫ u : ℝ in x..2, (1 / (pt u t₀ - refl ρ) - 1 / (pt u t₀ - ρ))).im| ≤
          f_tail (Nat.floor |t₀ - ρ.im|) := by
      obtain ⟨hρ_rect, hρ_not_loc⟩ := Finset.mem_sdiff.mp hρ
      have hρR := hZrect_sub hρ_rect
      obtain ⟨hfρ, hρ_lo, _, _, _⟩ := hZK_mem ρ (hZR_mem ρ hρR).1
      have hdist_gt : 7 / 8 < |t₀ - ρ.im| := by_contra fun hle ↦ hρ_not_loc (hZloc_all ρ
        (mem_disc_box_closedBall t₀ ρ hρ_lo (by linarith) (by rw [abs_sub_comm]; linarith)) hfρ)
      have hpt_norm (u : ℝ) (_ : u ∈ Set.Icc x 2) :
          ‖1 / (pt u t₀ - refl ρ) - 1 / (pt u t₀ - ρ)‖ ≤ 3 / |t₀ - ρ.im| ^ 2 := by
        have hnum : ‖refl ρ - ρ‖ ≤ 3 := by
          have hsub_eq : refl ρ - ρ = ((2 * σ₀ - 2 * ρ.re : ℝ) : ℂ) := by
            apply Complex.ext
            · simp [refl]; ring
            · simp [refl]
          rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hσ₀_lo, hσ₀_hi, (hZR_mem ρ hρR).2.1,
            (hZK_mem ρ (hZR_mem ρ hρR).1).2.2.1]
        have h1_im : |t₀ - ρ.im| ≤ ‖pt u t₀ - refl ρ‖ := by
          simpa [pt, refl] using Complex.abs_im_le_norm (pt u t₀ - refl ρ)
        have h2_im : |t₀ - ρ.im| ≤ ‖pt u t₀ - ρ‖ := by
          simpa [pt] using Complex.abs_im_le_norm (pt u t₀ - ρ)
        rw [div_sub_div _ _ (sub_ne_zero.mpr (hne_refl u ρ hρR))
          (sub_ne_zero.mpr (hne_z u ρ hρR)),
          show (1 : ℂ) * (pt u t₀ - ρ) - (pt u t₀ - refl ρ) * 1 = refl ρ - ρ by ring,
          norm_div, norm_mul, sq]
        exact div_le_div₀ (by positivity) hnum (by positivity)
          (mul_le_mul h1_im h2_im (abs_nonneg _) (norm_nonneg _))
      have hint_92 : |(∫ u : ℝ in x..2, (1 / (pt u t₀ - refl ρ) - 1 / (pt u t₀ - ρ))).im| ≤
          (9 / 2) / |t₀ - ρ.im| ^ 2 := by
        refine (Complex.abs_im_le_norm _).trans ((intervalIntegral.norm_integral_le_integral_norm
          hx.2).trans ((intervalIntegral.integral_mono_on hx.2
          ((intervalIntegrable_div_horiz x 2 t₀ 1 (refl ρ)
            (Or.inl (by simpa [refl] using ht₀_ne ρ (hZR_mem ρ hρR).1))).sub
            (intervalIntegrable_div_horiz x 2 t₀ 1 ρ
              (Or.inl (ht₀_ne ρ (hZR_mem ρ hρR).1)))).norm
          (continuous_const.intervalIntegrable _ _) fun u hu ↦ hpt_norm u hu).trans ?_))
        rw [intervalIntegral.integral_const, smul_eq_mul]
        calc (2 - x) * (3 / |t₀ - ρ.im| ^ 2) ≤ (3 / 2) * (3 / |t₀ - ρ.im| ^ 2) := by
              gcongr; linarith [hx.1, hσ₀_half]
          _ = (9 / 2) / |t₀ - ρ.im| ^ 2 := by ring
      rcases eq_or_ne (Nat.floor |t₀ - ρ.im|) 0 with hk0 | hkpos
      · rw [hk0]; simp only [f_tail, ↓reduceIte]
        have hsq_ge : (49 / 64 : ℝ) ≤ |t₀ - ρ.im| ^ 2 := by nlinarith
        exact hint_92.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
      · have hfl_pos : 1 ≤ Nat.floor |t₀ - ρ.im| := Nat.pos_of_ne_zero hkpos
        have hfl_ge1 : (1 : ℝ) ≤ (Nat.floor |t₀ - ρ.im| : ℝ) := by exact_mod_cast hfl_pos
        have hfl_le : (Nat.floor |t₀ - ρ.im| : ℝ) ≤ |t₀ - ρ.im| := Nat.floor_le (by linarith)
        have hfl_prod : (Nat.floor |t₀ - ρ.im| : ℝ) * ((Nat.floor |t₀ - ρ.im| : ℝ) + 1) ≤
            2 * |t₀ - ρ.im| ^ 2 := by nlinarith
        simp only [f_tail, hkpos, ↓reduceIte]
        exact hint_92.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith))
    have him_nat (n : ℕ) (z : ℂ) : ((n : ℂ) * z).im = (n : ℝ) * z.im := by simp
    simp only [Complex.im_sum, him_nat]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left (hterm_tail ρ hρ)
        (Nat.cast_nonneg _))).trans ((blaschke_bucket_sum_le hX_ge hT hXT hJ hZK_mem
          (fun z hz ↦ ⟨(hZR_mem z hz).1, (hZR_mem z hz).2.2.2⟩) ht₀_10 ht₀_T
          (Z_rect \ Z_loc) f_tail ((Finset.sdiff_subset).trans hZrect_sub) fun k ↦ by
            dsimp only [f_tail]; split_ifs <;> positivity).trans ?_)
    rw [Finset.sum_range_succ', show f_tail 0 = 6 by simp [f_tail],
      show ∑ k ∈ Finset.range (Nat.ceil T + 1), f_tail (k + 1) =
        12 * ∑ k ∈ Finset.range (Nat.ceil T + 1), (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [f_tail, Nat.succ_ne_zero, ↓reduceIte]; push_cast; ring]
    nlinarith [sum_inv_mul_succ_le (Nat.ceil T + 1), show 0 ≤ C_J * Real.log T by positivity]
  have hloc_sums :
      |(∑ ρ ∈ Z_rect ∩ Z_loc, ∫ u : ℝ in x..2,
          logDeriv (fun w : ℂ ↦ (w - refl ρ) ^ m ρ) (pt u t₀)).im| +
        |(∑ ρ ∈ Z_loc \ Z_rect, ∫ u : ℝ in x..2,
          logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) (pt u t₀)).im| ≤ 8 * C_J * Real.log T := by
    have hs1 : |(∑ ρ ∈ Z_rect ∩ Z_loc, ∫ u : ℝ in x..2,
        logDeriv (fun w : ℂ ↦ (w - refl ρ) ^ m ρ) (pt u t₀)).im| ≤
        ∑ ρ ∈ Z_rect ∩ Z_loc, 8 * (m ρ : ℝ) := by
      rw [Complex.im_sum]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ hρ ↦
        integral_logDeriv_pow_sub_horiz_im_abs_le hx.2 (refl ρ) (Or.inl (by
          simpa [refl] using ht₀_ne ρ (hZR_mem ρ (hZrect_sub (Finset.mem_inter.mp hρ).1)).1)) _)
    have hs2 : |(∑ ρ ∈ Z_loc \ Z_rect, ∫ u : ℝ in x..2,
        logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) (pt u t₀)).im| ≤
        ∑ ρ ∈ Z_loc \ Z_rect, 8 * (m ρ : ℝ) := by
      rw [Complex.im_sum]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ hρ ↦
        integral_logDeriv_pow_sub_horiz_im_abs_le hx.2 ρ
          ((hZloc_sep ρ (Finset.mem_sdiff.mp hρ).1).imp_right fun h ↦ by linarith [hx.1]) (m ρ))
    have htot_loc : (∑ ρ ∈ Z_rect ∩ Z_loc, 8 * (m ρ : ℝ)) +
        (∑ ρ ∈ Z_loc \ Z_rect, 8 * (m ρ : ℝ)) ≤ 8 * ((∑ w ∈ Z_loc, m w : ℕ) : ℝ) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun ρ h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1), ← Finset.mul_sum, Nat.cast_sum]
      gcongr; exact Finset.union_subset Finset.inter_subset_right Finset.sdiff_subset
    linarith
  have hFB_ld_cont : ContinuousOn (fun u : ℝ ↦ logDeriv F_B (pt u t₀)) (Set.uIcc x 2) :=
    fun u hu ↦ by
      rw [Set.uIcc_of_le hx.2] at hu; have hz_VR := hu_VR u ⟨by linarith [hx.1, hu.1], hu.2⟩
      have hda := hFB_an _ hz_VR
      exact ((hda.deriv.div hda (hFB_ne _ hz_VR)).continuousAt.comp_of_eq
        hcont_pt.continuousAt rfl).continuousWithinAt
  have hftc : L_B (pt 2 t₀) - L_B (pt x t₀) = ∫ u : ℝ in x..2, logDeriv F_B (pt u t₀) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_x hFB_ld_cont.intervalIntegrable).symm
  have hdecomp : ∫ u : ℝ in x..2, logDeriv F_B (pt u t₀) =
      (∫ u : ℝ in x..2, logDeriv q_loc (pt u t₀)) +
      (∑ ρ ∈ Z_rect ∩ Z_loc, ∫ u : ℝ in x..2,
        logDeriv (fun w : ℂ ↦ (w - refl ρ) ^ m ρ) (pt u t₀)) +
      (∑ ρ ∈ Z_loc \ Z_rect, ∫ u : ℝ in x..2,
        logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) (pt u t₀)) +
      (∑ ρ ∈ Z_rect \ Z_loc, (m ρ : ℂ) *
        ∫ u : ℝ in x..2, (1 / (pt u t₀ - refl ρ) - 1 / (pt u t₀ - ρ))) := by
    have hi1 ρ (hρ : ρ ∈ Z_rect ∩ Z_loc) :=
      let hρK := (hZR_mem ρ (hZrect_sub (Finset.mem_inter.mp hρ).1)).1
      intervalIntegrable_logDeriv_pow_sub_horiz x 2 t₀ (refl ρ)
        (Or.inl (by simpa [refl] using ht₀_ne ρ hρK)) (m ρ)
    have hi2 ρ (hρ : ρ ∈ Z_loc \ Z_rect) := intervalIntegrable_logDeriv_pow_sub_horiz x 2 t₀ ρ
      ((hZloc_sep ρ (Finset.mem_sdiff.mp hρ).1).imp_right fun h u hu ↦ by
        rw [Set.uIcc_of_le hx.2] at hu; linarith [hx.1, hu.1]) (m ρ)
    have hi3 ρ (hρ : ρ ∈ Z_rect \ Z_loc) :=
      let hρK := (hZR_mem ρ (hZrect_sub (Finset.mem_sdiff.mp hρ).1)).1
      ((intervalIntegrable_div_horiz x 2 t₀ 1 (refl ρ)
          (Or.inl (by simpa [refl] using ht₀_ne ρ hρK))).sub
        (intervalIntegrable_div_horiz x 2 t₀ 1 ρ (Or.inl (ht₀_ne ρ hρK)))).const_mul (m ρ : ℂ)
    have hhi1 := intervalIntegrable_finsetSum_apply _ _ hi1
    have hhi2 := intervalIntegrable_finsetSum_apply _ _ hi2
    have hhi3 := intervalIntegrable_finsetSum_apply _ _ hi3
    rw [intervalIntegral.integral_congr (fun u hu ↦ by
        have hu' := (Set.uIcc_of_le hx.2) ▸ hu
        exact hld_x u ⟨by linarith [hx.1, hu'.1], hu'.2⟩),
      intervalIntegral.integral_add (IntervalIntegrable.add
        (IntervalIntegrable.add hq_cont.intervalIntegrable hhi1) hhi2) hhi3,
      intervalIntegral.integral_add (IntervalIntegrable.add hq_cont.intervalIntegrable hhi1) hhi2,
      intervalIntegral.integral_add hq_cont.intervalIntegrable hhi1,
      intervalIntegral.integral_finsetSum hi1, intervalIntegral.integral_finsetSum hi2,
      intervalIntegral.integral_finsetSum hi3]
    congr 1; refine Finset.sum_congr rfl fun ρ _ ↦ intervalIntegral.integral_const_mul _ _
  have habs4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
    linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  change |(L_B (pt x t₀) - L_B (pt 2 t₀)).im| ≤ 46 * C_J * Real.log T
  rw [show (L_B (pt x t₀) - L_B (pt 2 t₀)).im = -(L_B (pt 2 t₀) - L_B (pt x t₀)).im by
      simp only [sub_im]; ring, abs_neg, hftc, hdecomp]
  simp only [add_im]
  exact (habs4 _ _ _ _).trans (by linarith [hq_int_bd, hloc_sums, htail_x_bd])

end Papers.arxiv_2502_15364
