module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, M. Manskova, "Norms of partial
   sums operators for a basis with respect to a filter", arXiv:2509.20002 (v1),
   https://arxiv.org/abs/2509.20002v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20002.WeakStarAcceptable

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.PSeries
import Mathlib.Basic.Real.Sign
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Acceptability in `ℓ_p` Spaces

Formalization of the `ℓ_p` weak-star acceptability results from Section 2 of V. Kadets and
M. Manskova, *Norms of partial sums operators for a basis with respect to a filter*
(`arXiv:2509.20002` (v1),
`Norms_partial_sums_for_F-basis.tex`):
Shkarin's coordinate-basis weak-star cluster characterization,
Shkarin's Gaussian obstruction for `1 < p < 2`, the `p > 2`
separation remark, and concrete `ℓ_p` witnesses.

## Main declarations

- `Papers.arxiv_2509_20002.clusterPt_zero_dualEquiv_lp_single_iff`,
  `Papers.arxiv_2509_20002.clusterPt_zero_dualEquiv_lp_single_iff_of_real`,
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_lp_of_not_summable_rpow_neg`,
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_lp_ofReal_of_not_summable_rpow_neg`:
  Shkarin's characterization of when `(a n • e n)` has `0` as a `σ(ℓ_{p'}, ℓ_p)`-cluster point,
  yielding `(w^*, ℓ_p^*)`-acceptability whenever `∑ (a n) ^ (-p)` diverges.
- `Papers.arxiv_2509_20002.not_summable_rpow_neg_of_isWeakStarAcceptable_lp`,
  `Papers.arxiv_2509_20002.not_summable_rpow_neg_of_isWeakStarAcceptable_lp_ofReal`,
  `Papers.arxiv_2509_20002.not_summable_rpow_neg_of_isWeakStarAcceptable_lp_of_le`:
  Shkarin's obstruction showing that every `(w^*, ℓ_p^*)`-acceptable sequence (`1 < p < 2`)
  satisfies `∑ (a n) ^ (-s) = ∞` for all `s ∈ (1, p)` (and `s ∈ [1, p)`).
- `Papers.arxiv_2509_20002.exists_isWeakStarAcceptable_lp_and_summable_rpow_neg`,
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_lp_three_sqrt_nat_succ`,
  `Papers.arxiv_2509_20002.summable_sqrt_nat_succ_rpow_neg_three`,
  `Papers.arxiv_2509_20002.not_clusterPt_zero_dualEquiv_lp_three_sqrt_nat_succ`:
  the `p > 2` separation remark and concrete `p = 3` witness.
- `Papers.arxiv_2509_20002.isWeakStarAcceptable_lp_three_halves_rpow_two_thirds`,
  `Papers.arxiv_2509_20002.not_isWeakStarAcceptable_lp_three_halves_nat_succ`:
  concrete positive and negative witnesses for `p = 3 / 2`.

## Source correspondence

`Norms_partial_sums_for_F-basis.tex` (Section 2):
- `\label{theorE*=ell_p}`: `Papers.arxiv_2509_20002.clusterPt_zero_dualEquiv_lp_single_iff`,
  `Papers.arxiv_2509_20002.clusterPt_zero_dualEquiv_lp_single_iff_of_real`,
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_lp_of_not_summable_rpow_neg`,
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_lp_ofReal_of_not_summable_rpow_neg`.
- `\label{theorE*=ell_p++}`:
  `Papers.arxiv_2509_20002.not_summable_rpow_neg_of_isWeakStarAcceptable_lp`,
  `Papers.arxiv_2509_20002.not_summable_rpow_neg_of_isWeakStarAcceptable_lp_ofReal`,
  `Papers.arxiv_2509_20002.not_summable_rpow_neg_of_isWeakStarAcceptable_lp_of_le`.
- Section 2 (`p > 2` remark):
  `Papers.arxiv_2509_20002.exists_isWeakStarAcceptable_lp_and_summable_rpow_neg`,
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_lp_three_sqrt_nat_succ`,
  `Papers.arxiv_2509_20002.summable_sqrt_nat_succ_rpow_neg_three`,
  `Papers.arxiv_2509_20002.not_clusterPt_zero_dualEquiv_lp_three_sqrt_nat_succ`.
-/

@[expose] public section

namespace Papers.arxiv_2509_20002

open Filter Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Shkarin's coordinate-basis cluster characterization -/

section CoordinateCluster

private lemma clusterPt_zero_dualEquiv_lp_single_iff_aux
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ⊤) (hp₀ : 0 < p.toReal) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    ClusterPt (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) p))
      (Filter.map (fun n ↦ StrongDual.toWeakDual
        (lp.dualEquiv ℝ ℕ q p hp (a n • lp.single q n (1 : ℝ)))) Filter.atTop) ↔
      ¬ Summable (fun n ↦ (a n) ^ (-p.toReal)) := by
  let f : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) p) := fun n ↦
    lp.dualEquiv ℝ ℕ q p hp (a n • lp.single q n (1 : ℝ))
  have hf_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) p) : f n x = a n * x n := by
    simp only [f, map_smul, smul_apply, smul_eq_mul,
      lp.dualEquiv_apply, lp.single_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
      tsum_ite_eq]
  constructor
  · intro hcl hsum
    have hmem : Memℓp (fun n ↦ (a n)⁻¹) p := by
      refine (memℓp_gen_iff hp₀).mpr (hsum.congr fun n ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha n)), Real.inv_rpow (ha n).le,
        Real.rpow_neg (ha n).le]
    let x : lp (fun _ : ℕ ↦ ℝ) p := ⟨fun n ↦ (a n)⁻¹, hmem⟩
    rw [weakDualClusterPt_zero_iff_forall_finset_lt] at hcl
    obtain ⟨n, -, hn_lt⟩ := hcl {x} 1 zero_lt_one 0
    have h1 : |f n x| < 1 := hn_lt x (Finset.mem_singleton_self x)
    have hval : f n x = 1 := by
      rw [hf_apply]
      exact mul_inv_cancel₀ (ha n).ne'
    rw [hval, abs_one] at h1
    exact lt_irrefl (1 : ℝ) h1
  · intro hdiv
    by_contra hnot
    rw [weakDualClusterPt_zero_iff_forall_finset_lt] at hnot
    push Not at hnot
    obtain ⟨s, ε, hε, N, hN⟩ := hnot
    have hsum_s : Summable (fun n ↦ ∑ y ∈ s, |y n| ^ p.toReal) :=
      summable_sum fun y _ ↦ by simpa [Real.norm_eq_abs] using (lp.memℓp y).summable hp₀
    have hle_sum : ∀ n ≥ N, ε ^ p.toReal * (a n) ^ (-p.toReal) ≤ ∑ y ∈ s, |y n| ^ p.toReal := by
      intro n hn
      obtain ⟨y, hys, hy_ge⟩ := hN n hn
      have hfn : |(f n) y| = a n * |y n| := by
        simp [hf_apply, abs_mul, abs_of_pos (ha n)]
      rw [StrongDual.toWeakDual_apply] at hy_ge
      have hdiv_le : ε * (a n)⁻¹ ≤ |y n| := by
        have hmul := mul_le_mul_of_nonneg_left hy_ge (inv_pos.mpr (ha n)).le
        rw [hfn, ← mul_assoc, inv_mul_cancel₀ (ha n).ne', one_mul] at hmul
        linarith [mul_comm ε (a n)⁻¹]
      have hrpow_le : (ε * (a n)⁻¹) ^ p.toReal ≤ |y n| ^ p.toReal :=
        Real.rpow_le_rpow (mul_nonneg hε.le (inv_pos.mpr (ha n)).le) hdiv_le hp₀.le
      rw [Real.mul_rpow hε.le (inv_pos.mpr (ha n)).le, Real.inv_rpow (ha n).le,
        ← Real.rpow_neg (ha n).le] at hrpow_le
      exact hrpow_le.trans
        (Finset.single_le_sum (fun z _ ↦ Real.rpow_nonneg (abs_nonneg (z n)) p.toReal) hys)
    apply hdiv
    have htail : Summable (fun m ↦ ε ^ p.toReal * (a (m + N)) ^ (-p.toReal)) := by
      refine (hsum_s.comp_injective (add_left_injective N)).of_nonneg_of_le
        (fun m ↦ mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg (ha _).le _))
        fun m ↦ hle_sum (m + N) (Nat.le_add_left N m)
    rw [← summable_nat_add_iff N]
    have hmul_inv := htail.mul_left (ε ^ p.toReal)⁻¹
    have hεp : ε ^ p.toReal ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    simpa [← mul_assoc, inv_mul_cancel₀ hεp] using hmul_inv

/-- **Coordinate-basis weak-star cluster criterion in `ℓ_p`**:
for Hölder conjugate exponents `1 < p, q < ∞` and positive reals `a : ℕ → ℝ`, `0` is a
`σ(ℓ_q, ℓ_p)`-cluster point of `(a n • e n)` iff `∑ n, (a n) ^ (-p)` diverges. -/
theorem clusterPt_zero_dualEquiv_lp_single_iff
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ⊤) (hq : q ≠ ⊤) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    ClusterPt (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) p))
      (Filter.map (fun n ↦ StrongDual.toWeakDual
        (lp.dualEquiv ℝ ℕ q p hp (a n • lp.single q n (1 : ℝ)))) Filter.atTop) ↔
      ¬ Summable (fun n ↦ (a n) ^ (-p.toReal)) :=
  clusterPt_zero_dualEquiv_lp_single_iff_aux hp
    (ENNReal.HolderConjugate.toReal_of_ne_top hp hq).pos a ha

/-- Real-exponent version of `clusterPt_zero_dualEquiv_lp_single_iff`. -/
theorem clusterPt_zero_dualEquiv_lp_single_iff_of_real
    {p p' : ℝ} (hpq : p.HolderConjugate p') (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    let : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by simpa using ENNReal.ofReal_le_ofReal (Real.holderConjugate_iff.mp hpq).1.le⟩
    let : Fact (1 ≤ ENNReal.ofReal p') :=
      ⟨by simpa using ENNReal.ofReal_le_ofReal (Real.holderConjugate_iff.mp hpq.symm).1.le⟩
    ClusterPt (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)))
      (Filter.map (fun n ↦ StrongDual.toWeakDual
        ((@lp.dualEquiv ℝ ℕ _ (ENNReal.ofReal p') (ENNReal.ofReal p) _ _
          hpq.symm.ennrealOfReal ENNReal.ofReal_ne_top)
          (a n • lp.single (ENNReal.ofReal p') n (1 : ℝ)))) Filter.atTop) ↔
      ¬ Summable (fun n ↦ (a n) ^ (-p)) := by
  let : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (Real.holderConjugate_iff.mp hpq).1.le⟩
  let : Fact (1 ≤ ENNReal.ofReal p') :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (Real.holderConjugate_iff.mp hpq.symm).1.le⟩
  let : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') := hpq.ennrealOfReal
  simpa [ENNReal.toReal_ofReal hpq.nonneg] using
    clusterPt_zero_dualEquiv_lp_single_iff (p := ENNReal.ofReal p)
      (q := ENNReal.ofReal p') ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top a ha

/-- **Sufficient condition for `(w^*, ℓ_p^*)`-acceptability**:
for `1 ≤ p < ∞`, any positive sequence `a : ℕ → ℝ` with `∑ n, (a n) ^ (-p) = ∞` is
`(w^*, ℓ_p^*)`-acceptable. -/
theorem isWeakStarAcceptable_lp_of_not_summable_rpow_neg
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hdiv : ¬ Summable (fun n ↦ (a n) ^ (-p.toReal))) :
    IsWeakStarAcceptable (lp (fun _ : ℕ ↦ ℝ) p) a := by
  have hp1 : 1 ≤ p := Fact.out
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hpR_pos : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp
  let q : ℝ≥0∞ := p.conjExponent
  have hq1 : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1.out
  refine isWeakStarAcceptable_iff.mpr ⟨ha, fun n ↦
    lp.dualEquiv ℝ ℕ q p hp (a n • lp.single q n (1 : ℝ)), fun n ↦ ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (ha n).le,
      lp.norm_single hq_pos, norm_one, mul_one]
  · exact (clusterPt_zero_dualEquiv_lp_single_iff_aux hp hpR_pos a ha).mpr hdiv

/-- Real-exponent version of `isWeakStarAcceptable_lp_of_not_summable_rpow_neg`. -/
theorem isWeakStarAcceptable_lp_ofReal_of_not_summable_rpow_neg
    {p : ℝ} (hp1 : 1 ≤ p) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hdiv : ¬ Summable (fun n ↦ (a n) ^ (-p))) :
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1⟩
    IsWeakStarAcceptable (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) a := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1⟩
  refine isWeakStarAcceptable_lp_of_not_summable_rpow_neg ENNReal.ofReal_ne_top a ha ?_
  rwa [ENNReal.toReal_ofReal (zero_le_one.trans hp1)]

end CoordinateCluster

/-! ### 2. Shkarin's Gaussian obstruction for `1 < p < 2` -/

section ShkarinGaussian

open MeasureTheory ProbabilityTheory

private lemma gaussianReal_abs_lt_le {v : ℝ≥0} (hv : v ≠ 0) (ε : ℝ) :
    gaussianReal 0 v {x : ℝ | |x| < ε} ≤ ENNReal.ofReal (2 * ε / √(2 * π * (v : ℝ))) := by
  have hset : {x : ℝ | |x| < ε} = Set.Ioo (-ε) ε := by
    ext x
    simp [abs_lt]
  rw [hset, gaussianReal_apply 0 hv]
  have hpdf_le : ∀ x : ℝ, gaussianPDF 0 v x ≤ ENNReal.ofReal ((√(2 * π * (v : ℝ)))⁻¹) := fun x ↦ by
    rw [gaussianPDF_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal, sub_zero]
    have hexp : Real.exp (-(x ^ 2) / (2 * (v : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc ∫⁻ x in Set.Ioo (-ε) ε, gaussianPDF 0 v x
      ≤ ∫⁻ _ in Set.Ioo (-ε) ε, ENNReal.ofReal ((√(2 * π * (v : ℝ)))⁻¹) :=
        lintegral_mono hpdf_le
    _ = ENNReal.ofReal ((√(2 * π * (v : ℝ)))⁻¹) * volume (Set.Ioo (-ε) ε) :=
        setLIntegral_const _ _
    _ = ENNReal.ofReal ((√(2 * π * (v : ℝ)))⁻¹) * ENNReal.ofReal (2 * ε) := by
        rw [Real.volume_Ioo]
        congr 2
        ring
    _ = ENNReal.ofReal (2 * ε / √(2 * π * (v : ℝ))) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)), div_eq_mul_inv, mul_comm]

private lemma lintegral_rpow_abs_gaussianReal_le {pR : ℝ} (hp0 : 0 < pR) (hp2 : pR < 2)
    (v : ℝ≥0) :
    ∫⁻ y : ℝ, ENNReal.ofReal (|y| ^ pR) ∂gaussianReal 0 v ≤
      ENNReal.ofReal (2 * (v : ℝ) ^ (pR / 2)) := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var, lintegral_dirac' _ (by fun_prop)]
    simp [Real.zero_rpow hp0.ne', Real.zero_rpow (half_pos hp0).ne']
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hpt : ∀ y : ℝ, |y| ^ pR ≤ (v : ℝ) ^ (pR / 2) + (v : ℝ) ^ (pR / 2 - 1) * y ^ 2 := by
    intro y
    have hy_eq : |y| ^ pR = (y ^ 2) ^ (pR / 2) := by
      rw [← sq_abs y, ← Real.rpow_natCast |y| 2, ← Real.rpow_mul (abs_nonneg y)]
      congr 1
      ring
    rw [hy_eq]
    rcases le_or_gt (y ^ 2) (v : ℝ) with hy | hy
    · have h1 : (y ^ 2) ^ (pR / 2) ≤ (v : ℝ) ^ (pR / 2) :=
        Real.rpow_le_rpow (sq_nonneg y) hy (by positivity)
      have h2 : 0 ≤ (v : ℝ) ^ (pR / 2 - 1) * y ^ 2 := by positivity
      linarith
    · have ht1 : 1 ≤ y ^ 2 / (v : ℝ) := (one_le_div hv_pos).mpr hy.le
      have hp_half_le : pR / 2 ≤ 1 := by linarith
      have hrpow_le : (y ^ 2 / (v : ℝ)) ^ (pR / 2) ≤ y ^ 2 / (v : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1 hp_half_le
      have hmul : (y ^ 2) ^ (pR / 2) ≤ (v : ℝ) ^ (pR / 2 - 1) * y ^ 2 := by
        have hsplit : y ^ 2 = (y ^ 2 / (v : ℝ)) * (v : ℝ) := by
          field_simp [hv_pos.ne']
        calc (y ^ 2) ^ (pR / 2)
            = ((y ^ 2 / (v : ℝ)) * (v : ℝ)) ^ (pR / 2) := by rw [← hsplit]
          _ = (y ^ 2 / (v : ℝ)) ^ (pR / 2) * (v : ℝ) ^ (pR / 2) :=
              Real.mul_rpow (by positivity) hv_pos.le
          _ ≤ (y ^ 2 / (v : ℝ)) * (v : ℝ) ^ (pR / 2) :=
              mul_le_mul_of_nonneg_right hrpow_le (by positivity)
          _ = (v : ℝ) ^ (pR / 2 - 1) * y ^ 2 := by
              rw [Real.rpow_sub_one hv_pos.ne']
              ring
      have h1 : 0 ≤ (v : ℝ) ^ (pR / 2) := by positivity
      linarith
  have hint_sq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 v) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_norm_pow (by norm_num)
  have hlint_sq : ∫⁻ y : ℝ, ENNReal.ofReal (y ^ 2) ∂gaussianReal 0 v = ENNReal.ofReal (v : ℝ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun y ↦ sq_nonneg y),
      TauCeti.Probability.integral_sq_gaussianReal]
    simp
  calc ∫⁻ y : ℝ, ENNReal.ofReal (|y| ^ pR) ∂gaussianReal 0 v
      ≤ ∫⁻ y : ℝ, (ENNReal.ofReal ((v : ℝ) ^ (pR / 2)) +
          ENNReal.ofReal ((v : ℝ) ^ (pR / 2 - 1)) * ENNReal.ofReal (y ^ 2)) ∂gaussianReal 0 v := by
        refine lintegral_mono fun y ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt y)
    _ = ∫⁻ _ : ℝ, ENNReal.ofReal ((v : ℝ) ^ (pR / 2)) ∂gaussianReal 0 v +
          ENNReal.ofReal ((v : ℝ) ^ (pR / 2 - 1)) *
            ∫⁻ y : ℝ, ENNReal.ofReal (y ^ 2) ∂gaussianReal 0 v := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul _ (by fun_prop)]
    _ = ENNReal.ofReal ((v : ℝ) ^ (pR / 2)) +
          ENNReal.ofReal ((v : ℝ) ^ (pR / 2 - 1)) * ENNReal.ofReal (v : ℝ) := by
        simp [hlint_sq]
    _ = ENNReal.ofReal (2 * (v : ℝ) ^ (pR / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          Real.rpow_sub_one hv_pos.ne']
        congr 1
        field_simp [hv_pos.ne']
        ring

private lemma finset_sum_rpow_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne']
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (Real.rpow_add_le_add_rpow (hf i) (Finset.sum_nonneg fun _ _ ↦ hf _) hr0.le hr1).trans
      ?_
    gcongr

private lemma ofReal_tsum_of_nonneg {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (hf : Summable f) :
    ENNReal.ofReal (∑' n, f n) = ∑' n, ENNReal.ofReal (f n) := by
  lift f to ℕ → ℝ≥0 using hf_nn
  change Summable (fun i ↦ (f i : ℝ)) at hf
  rw [NNReal.summable_coe] at hf
  rw [← NNReal.coe_tsum, ENNReal.ofReal_coe_nnreal]
  simp_rw [ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.tsum_coe_eq hf.hasSum).symm

private lemma hasLaw_finset_sum_mul_gaussianReal {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
    (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_law : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hξ_ind : iIndepFun ξ P)
    (c : ι → ℝ) (S : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ S, c i * ξ i ω)
      (gaussianReal 0 (∑ i ∈ S, c i ^ 2).toNNReal) P := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨aemeasurable_const, ?_⟩
    simp [Measure.map_const]
  | @insert i s hi ih =>
    let g : ι → Ω → ℝ := fun j ω ↦ c j * ξ j ω
    have hg_meas : ∀ j, Measurable (g j) := fun j ↦ measurable_const.mul (hξ_meas j)
    have hg_ind : iIndepFun g P :=
      hξ_ind.comp (fun j x ↦ c j * x) (fun j ↦ measurable_const_mul (c j))
    have hind : IndepFun (∑ j ∈ s, g j) (g i) P :=
      hg_ind.indepFun_finsetSum_of_notMem hg_meas hi
    have hi_law : HasLaw (g i) (gaussianReal 0 (c i ^ 2).toNNReal) P := by
      convert gaussianReal_const_mul (hξ_law i) (c i) using 2
      · simp
      · ext
        simp [Real.coe_toNNReal _ (sq_nonneg _)]
    have ih' : HasLaw (∑ j ∈ s, g j) (gaussianReal 0 (∑ j ∈ s, c j ^ 2).toNNReal) P := by
      convert ih using 1
      ext ω
      simp [g]
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind.symm hi_law ih'
    have hsum_eq : g i + ∑ j ∈ s, g j = fun ω ↦ ∑ j ∈ insert i s, c j * ξ j ω := by
      ext ω
      simp [g, Finset.sum_insert hi]
    have hvar_eq : (c i ^ 2).toNNReal + (∑ j ∈ s, c j ^ 2).toNNReal =
        (∑ j ∈ insert i s, c j ^ 2).toNNReal := by
      ext
      simp only [NNReal.coe_add, Finset.sum_insert hi,
        Real.coe_toNNReal _ (sq_nonneg _),
        Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [Real.coe_toNNReal]
      exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hsum_eq, zero_add, hvar_eq] at hmap
    exact ⟨(Finset.measurable_fun_sum _ fun j _ ↦ hg_meas j).aemeasurable, hmap⟩

private lemma dual_extremal_unit_lp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤) {a : ℝ} (ha : 0 < a)
    (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) p)) (hf : ‖f‖ = a) :
    ∃ z : lp (fun _ : ℕ ↦ ℝ) p, ‖z‖ = 1 ∧ f z = a := by
  have hconj := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hp_pos : 0 < p.toReal := hconj.pos
  have hq_pos : 0 < q.toReal := hconj.symm.pos
  let φ : lp (fun _ : ℕ ↦ ℝ) q := (lp.dualEquiv ℝ ℕ q p hp).symm f
  let u : lp (fun _ : ℕ ↦ ℝ) q := a⁻¹ • φ
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le,
      (lp.dualEquiv ℝ ℕ q p hp).symm.norm_map, hf, inv_mul_cancel₀ ha.ne']
  have hu_sum : ∑' k', |u k'| ^ q.toReal = 1 := by
    simpa [Real.norm_eq_abs, hu_norm, Real.one_rpow] using (lp.norm_rpow_eq_tsum hq_pos u).symm
  let zCoord : ℕ → ℝ := fun k' ↦ Real.sign (u k') * |u k'| ^ (q.toReal - 1)
  have hz_rpow : ∀ k', |zCoord k'| ^ p.toReal = |u k'| ^ q.toReal := fun k' ↦ by
    dsimp only [zCoord]
    rcases eq_or_ne (u k') 0 with hk | hk
    · simp [hk, Real.zero_rpow hp_pos.ne', Real.zero_rpow hq_pos.ne']
    · have hsign : |Real.sign (u k')| = 1 := by
        rcases Real.sign_apply_eq_of_ne_zero (u k') hk with hs | hs <;> simp [hs]
      rw [abs_mul, hsign, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), hconj.symm.sub_one_mul_conj]
  have hmem : Memℓp zCoord p := by
    refine (memℓp_gen_iff hp_pos).mpr ?_
    simpa only [Real.norm_eq_abs, hz_rpow] using (lp.memℓp u).summable hq_pos
  let z : lp (fun _ : ℕ ↦ ℝ) p := ⟨zCoord, hmem⟩
  refine ⟨z, ?_, ?_⟩
  · have hzp : ‖z‖ ^ p.toReal = 1 := by
      rw [lp.norm_rpow_eq_tsum hp_pos]
      simpa only [Real.norm_eq_abs, z, hz_rpow] using hu_sum
    exact Real.rpow_left_injOn hp_pos.ne' (norm_nonneg z) zero_le_one
      (by simpa [Real.one_rpow] using hzp)
  · have hf_eq : f = lp.dualEquiv ℝ ℕ q p hp φ :=
      ((lp.dualEquiv ℝ ℕ q p hp).apply_symm_apply f).symm
    have hφ_eq : ∀ k', φ k' = a * u k' := fun k' ↦ by
      simp only [u, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ ha.ne', one_mul]
    have hterm : ∀ k', φ k' * z k' = a * |u k'| ^ q.toReal := fun k' ↦ by
      rw [hφ_eq k', mul_assoc]
      congr 1
      change u k' * (Real.sign (u k') * |u k'| ^ (q.toReal - 1)) = |u k'| ^ q.toReal
      have hsign_mul : u k' * Real.sign (u k') = |u k'| := by
        rcases lt_trichotomy (u k') 0 with hlt | hk0 | hgt
        · rw [Real.sign_of_neg hlt, mul_neg_one, abs_of_neg hlt]
        · simp [hk0]
        · rw [Real.sign_of_pos hgt, mul_one, abs_of_pos hgt]
      rw [← mul_assoc, hsign_mul]
      rcases eq_or_ne (u k') 0 with hk | hk
      · simp [hk, Real.zero_rpow hq_pos.ne']
      · rw [← Real.rpow_one_add' (abs_nonneg _) (by linarith), add_sub_cancel]
    calc f z = lp.dualEquiv ℝ ℕ q p hp φ z := by rw [← hf_eq]
      _ = ∑' k', φ k' * z k' := lp.dualEquiv_apply hp φ z
      _ = ∑' k', a * |u k'| ^ q.toReal := tsum_congr hterm
      _ = a * ∑' k', |u k'| ^ q.toReal := tsum_mul_left
      _ = a := by rw [hu_sum, mul_one]

private lemma lintegral_lp_sum_gaussian_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    (hpR_pos : 0 < p.toReal) (hpR2 : p.toReal < 2) {M : ℕ}
    (ξ : Fin M → Ω → ℝ) (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_law : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hξ_ind : iIndepFun ξ P)
    (w : Fin M → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (z : Fin M → lp (fun _ : ℕ ↦ ℝ) p) (hz_norm : ∀ i, ‖z i‖ = 1) :
    ∫⁻ ω, ENNReal.ofReal (‖∑ i : Fin M, (w i * ξ i ω) • z i‖ ^ p.toReal) ∂P ≤
      ENNReal.ofReal (2 * ∑ i : Fin M, (w i) ^ p.toReal) := by
  let pR : ℝ := p.toReal
  let Y : Ω → lp (fun _ : ℕ ↦ ℝ) p := fun ω ↦ ∑ i : Fin M, (w i * ξ i ω) • z i
  have hY_coord : ∀ ω k', (Y ω) k' = ∑ i : Fin M, (w i * z i k') * ξ i ω := fun ω k' ↦ by
    simp only [Y, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_eq : ∀ ω, ENNReal.ofReal (‖Y ω‖ ^ pR) =
      ∑' k', ENNReal.ofReal (|(Y ω) k'| ^ pR) := fun ω ↦ by
    rw [lp.norm_rpow_eq_tsum hpR_pos (Y ω)]
    simpa only [Real.norm_eq_abs] using ofReal_tsum_of_nonneg
      (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (by simpa [Real.norm_eq_abs] using (lp.memℓp (Y ω)).summable hpR_pos)
  have hmeas_eval : ∀ k', Measurable fun ω ↦ (Y ω) k' := fun k' ↦ by
    simp_rw [hY_coord _ k']
    exact Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.mul (hξ_meas i)
  have hmeas_coord : ∀ k', Measurable fun ω ↦ ENNReal.ofReal (|(Y ω) k'| ^ pR) := fun k' ↦
    ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp (hmeas_eval k')).pow_const pR)
  have hcoord_le : ∀ k', ∫⁻ ω, ENNReal.ofReal (|(Y ω) k'| ^ pR) ∂P ≤
      ENNReal.ofReal (2 * ∑ i : Fin M, (w i) ^ pR * |z i k'| ^ pR) := fun k' ↦ by
    let c : Fin M → ℝ := fun i ↦ w i * z i k'
    let v : ℝ≥0 := (∑ i : Fin M, c i ^ 2).toNNReal
    have hv_coe : (v : ℝ) = ∑ i : Fin M, c i ^ 2 :=
      Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hlaw := hasLaw_finset_sum_mul_gaussianReal ξ hξ_meas hξ_law hξ_ind c Finset.univ
    have hfun_eq : (fun ω ↦ (Y ω) k') = (fun ω ↦ ∑ i ∈ Finset.univ, c i * ξ i ω) :=
      funext fun ω ↦ hY_coord ω k'
    rw [← hfun_eq] at hlaw
    have hmap : ∫⁻ ω, ENNReal.ofReal (|(Y ω) k'| ^ pR) ∂P =
        ∫⁻ y : ℝ, ENNReal.ofReal (|y| ^ pR) ∂gaussianReal 0 v := by
      rw [← hlaw.map_eq, lintegral_map (by fun_prop) (hmeas_eval k')]
    rw [hmap]
    refine (lintegral_rpow_abs_gaussianReal_le hpR_pos hpR2 v).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [hv_coe]
    have hrpow_sub := finset_sum_rpow_le_sum_rpow Finset.univ (fun i ↦ c i ^ 2)
      (fun _ ↦ sq_nonneg _) (half_pos hpR_pos) (by linarith)
    refine hrpow_sub.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hsq_rpow : (c i ^ 2) ^ (pR / 2) = |c i| ^ pR := by
      rw [← sq_abs (c i), ← Real.rpow_natCast |c i| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      ring
    rw [hsq_rpow]
    dsimp only [c]
    rw [abs_mul, abs_of_nonneg (hw_nn i), Real.mul_rpow (hw_nn i) (abs_nonneg _)]
  calc ∫⁻ ω, ENNReal.ofReal (‖Y ω‖ ^ pR) ∂P
      = ∫⁻ ω, ∑' k', ENNReal.ofReal (|(Y ω) k'| ^ pR) ∂P := lintegral_congr hnorm_eq
    _ = ∑' k', ∫⁻ ω, ENNReal.ofReal (|(Y ω) k'| ^ pR) ∂P :=
        lintegral_tsum fun k' ↦ (hmeas_coord k').aemeasurable
    _ ≤ ∑' k', ENNReal.ofReal (2 * ∑ i : Fin M, (w i) ^ pR * |z i k'| ^ pR) :=
        tsum_le_tsum hcoord_le
    _ = ∑' k', ∑ i : Fin M, ENNReal.ofReal (2 * (w i) ^ pR * |z i k'| ^ pR) := by
        refine tsum_congr fun k' ↦ ?_
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
        · exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc]
        · exact fun i _ ↦ mul_nonneg zero_le_two
            (mul_nonneg (Real.rpow_nonneg (hw_nn i) _) (Real.rpow_nonneg (abs_nonneg _) _))
    _ = ∑ i : Fin M, ∑' k', ENNReal.ofReal (2 * (w i) ^ pR * |z i k'| ^ pR) :=
        Summable.tsum_finsetSum fun i _ ↦ CompleteLattice.summable
    _ = ∑ i : Fin M, ENNReal.ofReal (2 * (w i) ^ pR) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsum_z0 : Summable fun k' ↦ |z i k'| ^ pR := by
          simpa [Real.norm_eq_abs] using (lp.memℓp (z i)).summable hpR_pos
        have hsum_z : Summable fun k' ↦ 2 * (w i) ^ pR * |z i k'| ^ pR :=
          hsum_z0.mul_left (2 * (w i) ^ pR)
        have hnn_z : ∀ k', 0 ≤ 2 * (w i) ^ pR * |z i k'| ^ pR := fun k' ↦
          mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (hw_nn i) _))
            (Real.rpow_nonneg (abs_nonneg _) _)
        rw [← ofReal_tsum_of_nonneg hnn_z hsum_z, tsum_mul_left]
        have htsum_z : ∑' k', |z i k'| ^ pR = 1 := by
          simpa [Real.norm_eq_abs, hz_norm i, Real.one_rpow] using
            (lp.norm_rpow_eq_tsum hpR_pos (z i)).symm
        rw [htsum_z, mul_one]
    _ = ENNReal.ofReal (2 * ∑ i : Fin M, (w i) ^ pR) := by
        have hnn_w : ∀ i ∈ Finset.univ, 0 ≤ 2 * (w i) ^ pR := fun i _ ↦
          mul_nonneg zero_le_two (Real.rpow_nonneg (hw_nn i) _)
        rw [← ENNReal.ofReal_sum_of_nonneg hnn_w, ← Finset.mul_sum]

private lemma meas_forall_abs_lt_gaussian_le {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {k M : ℕ} (P : Measure (Fin k → Ω₀)) (hP : P = Measure.pi (fun _ : Fin k ↦ μ₀))
    (G : Fin k → Fin M → (Fin k → Ω₀) → ℝ)
    (hG_meas : ∀ j i, Measurable (G j i))
    (hG_law : ∀ j i, HasLaw (G j i) (gaussianReal 0 1) P)
    (hG_ind_j : ∀ j, iIndepFun (G j) P)
    (hG_block : ∀ j i ω, G j i ω = G j i (fun _ ↦ ω j))
    (xStar : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) p))
    (w : Fin M → ℝ) (z : Fin M → lp (fun _ : ℕ ↦ ℝ) p) (i₀ : Fin M)
    {σ ε : ℝ} (hσ_pos : 0 < σ) (hσ_eq : w i₀ * xStar (z i₀) = σ) (hε_pos : 0 < ε) :
    P {ω | ∀ j : Fin k, |xStar (∑ i : Fin M, (w i * G j i ω) • z i)| < ε} ≤
      ENNReal.ofReal ((2 / √(2 * π) * ε / σ) ^ k) := by
  subst hP
  let Y : Fin k → (Fin k → Ω₀) → lp (fun _ : ℕ ↦ ℝ) p := fun j ω ↦
    ∑ i : Fin M, (w i * G j i ω) • z i
  let c : Fin M → ℝ := fun i ↦ w i * xStar (z i)
  let v₀ : ℝ≥0 := (∑ i : Fin M, c i ^ 2).toNNReal
  have hv₀_coe : (v₀ : ℝ) = ∑ i : Fin M, c i ^ 2 :=
    Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hv₀_ge : σ ^ 2 ≤ (v₀ : ℝ) := by
    rw [hv₀_coe, ← hσ_eq]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (c i)) (Finset.mem_univ i₀)
  have hv₀_pos : 0 < (v₀ : ℝ) := lt_of_lt_of_le (sq_pos_of_pos hσ_pos) hv₀_ge
  have hv₀_ne : v₀ ≠ 0 := (NNReal.coe_pos.mp hv₀_pos).ne'
  have hω_ind : iIndepFun (fun j (ω : Fin k → Ω₀) ↦ ω j) (Measure.pi fun _ ↦ μ₀) :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  let ψ : Fin k → Ω₀ → ℝ := fun j ξ ↦ xStar (∑ i : Fin M, (w i * G j i (fun _ ↦ ξ)) • z i)
  have hψ_meas : ∀ j, Measurable (ψ j) := fun j ↦ by
    have hsum_eq : (fun ξ ↦ ψ j ξ) =
        fun ξ ↦ ∑ i : Fin M, c i * G j i (fun _ ↦ ξ) := funext fun ξ ↦ by
      simp only [ψ, map_sum, map_smul, smul_eq_mul, c]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    change Measurable fun ξ ↦ ψ j ξ
    rw [hsum_eq]
    exact Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.mul
      ((hG_meas j i).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id))
  have hZ_eq : ∀ j ω, xStar (Y j ω) = ψ j (ω j) := fun j ω ↦ by
    simp only [Y, ψ, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hG_block j i ω]
  have hZ_ind : iIndepFun (fun j ω ↦ xStar (Y j ω)) (Measure.pi fun _ ↦ μ₀) := by
    simpa only [Function.comp_def, hZ_eq] using hω_ind.comp ψ hψ_meas
  have hZ_term : ∀ j, (Measure.pi fun _ : Fin k ↦ μ₀) {ω | |xStar (Y j ω)| < ε} ≤
      ENNReal.ofReal (2 / √(2 * π) * ε / σ) := fun j ↦ by
    have hlaw := hasLaw_finset_sum_mul_gaussianReal (G j) (hG_meas j) (hG_law j)
      (hG_ind_j j) c Finset.univ
    have hfun_eq : (fun ω ↦ xStar (Y j ω)) = (fun ω ↦ ∑ i ∈ Finset.univ, c i * G j i ω) :=
      funext fun ω ↦ by
        simp only [Y, map_sum, map_smul, smul_eq_mul, c]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← hfun_eq] at hlaw
    have hmeas_Z : Measurable (fun ω ↦ xStar (Y j ω)) := by
      have hcomp : Measurable (fun ω : Fin k → Ω₀ ↦ ψ j (ω j)) :=
        (hψ_meas j).comp (measurable_pi_apply j)
      simpa only [← hZ_eq j] using hcomp
    have hmap : (Measure.pi fun _ : Fin k ↦ μ₀) {ω | |xStar (Y j ω)| < ε} =
        gaussianReal 0 v₀ {x : ℝ | |x| < ε} := by
      have hpre : {ω | |xStar (Y j ω)| < ε} = (fun ω ↦ xStar (Y j ω)) ⁻¹' {x : ℝ | |x| < ε} := rfl
      rw [hpre, ← Measure.map_apply hmeas_Z (measurableSet_lt continuous_abs.measurable
        measurable_const), hlaw.map_eq]
    rw [hmap]
    refine (gaussianReal_abs_lt_le hv₀_ne ε).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsqrt_ge : √(2 * π) * σ ≤ √(2 * π * (v₀ : ℝ)) := by
      rw [Real.sqrt_mul (mul_nonneg zero_le_two Real.pi_pos.le) (v₀ : ℝ)]
      gcongr
      rw [← Real.sqrt_sq hσ_pos.le]
      exact Real.sqrt_le_sqrt hv₀_ge
    calc 2 * ε / √(2 * π * (v₀ : ℝ))
        ≤ 2 * ε / (√(2 * π) * σ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_ge
      _ = 2 / √(2 * π) * ε / σ := by ring
  have hinter_eq : {ω | ∀ j : Fin k, |xStar (Y j ω)| < ε} =
      ⋂ j : Fin k, {ω | |xStar (Y j ω)| < ε} := by
    ext ω
    simp
  have hmeas_set : ∀ j : Fin k,
      MeasurableSet[MeasurableSpace.comap (fun ω ↦ xStar (Y j ω)) inferInstance]
        {ω | |xStar (Y j ω)| < ε} := fun j ↦
    ⟨{x : ℝ | |x| < ε}, measurableSet_lt continuous_abs.measurable measurable_const, rfl⟩
  rw [show {ω | ∀ j : Fin k, |xStar (∑ i : Fin M, (w i * G j i ω) • z i)| < ε} =
    ⋂ j : Fin k, {ω | |xStar (Y j ω)| < ε} from hinter_eq, hZ_ind.meas_iInter hmeas_set]
  have hnn_term : 0 ≤ 2 / √(2 * π) * ε / σ := by positivity
  calc ∏ j : Fin k, (Measure.pi fun _ : Fin k ↦ μ₀) {ω | |xStar (Y j ω)| < ε}
      ≤ ∏ _j : Fin k, ENNReal.ofReal (2 / √(2 * π) * ε / σ) :=
        Finset.prod_le_prod fun j _ ↦ hZ_term j
    _ = ENNReal.ofReal ((2 / √(2 * π) * ε / σ) ^ k) := by
        rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow hnn_term]

private lemma pi_gaussianReal_coord_hasLaw {k M : ℕ} (j : Fin k) (i : Fin M) :
    HasLaw (fun ω : Fin k → Fin M → ℝ ↦ ω j i) (gaussianReal 0 1)
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) := by
  let μ₀ : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
  let P : Measure (Fin k → Fin M → ℝ) := Measure.pi fun _ : Fin k ↦ μ₀
  refine ⟨((measurable_pi_apply i).comp (measurable_pi_apply j)).aemeasurable, ?_⟩
  have hj : P.map (fun ω ↦ ω j) = μ₀ := (measurePreserving_eval (fun _ : Fin k ↦ μ₀) j).map_eq
  have hi : μ₀.map (fun ξ : Fin M → ℝ ↦ ξ i) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin M ↦ gaussianReal 0 1) i).map_eq
  change P.map ((fun ξ : Fin M → ℝ ↦ ξ i) ∘ (fun ω ↦ ω j)) = gaussianReal 0 1
  rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply j), hj, hi]

private lemma pi_gaussianReal_coord_iIndepFun {k M : ℕ} (j : Fin k) :
    iIndepFun (fun i (ω : Fin k → Fin M → ℝ) ↦ ω j i)
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) := by
  let μ₀ : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
  let P : Measure (Fin k → Fin M → ℝ) := Measure.pi fun _ : Fin k ↦ μ₀
  have hμ₀ : iIndepFun (fun i (ξ : Fin M → ℝ) ↦ ξ i) μ₀ :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hμ₀ ⊢
  intro T sets hsets
  have hj : MeasurePreserving (fun ω : Fin k → Fin M → ℝ ↦ ω j) P μ₀ :=
    measurePreserving_eval (fun _ : Fin k ↦ μ₀) j
  have hinter : (⋂ i ∈ T, (fun ω : Fin k → Fin M → ℝ ↦ ω j i) ⁻¹' sets i) =
      (fun ω : Fin k → Fin M → ℝ ↦ ω j) ⁻¹' (⋂ i ∈ T, (fun ξ : Fin M → ℝ ↦ ξ i) ⁻¹' sets i) := by
    ext ω
    simp
  have hmeas_inter : MeasurableSet (⋂ i ∈ T, (fun ξ : Fin M → ℝ ↦ ξ i) ⁻¹' sets i) :=
    Finset.measurableSet_biInter T fun i hi ↦ (hsets i hi).preimage (measurable_pi_apply i)
  rw [hinter, hj.measure_preimage hmeas_inter.nullMeasurableSet, hμ₀ T hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hmeas_i : MeasurableSet ((fun ξ : Fin M → ℝ ↦ ξ i) ⁻¹' sets i) :=
    (hsets i hi).preimage (measurable_pi_apply i)
  exact (hj.measure_preimage hmeas_i.nullMeasurableSet).symm

private lemma markov_rpow_union_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {k : ℕ} (hk : 1 ≤ k) {pR : ℝ} (hpR_pos : 0 < pR)
    (f : Fin k → Ω → ℝ) (hf_meas : ∀ j, Measurable (f j))
    {S R : ℝ} (hS_nn : 0 ≤ S) (hR_pos : 0 < R)
    (hRp : R ^ pR = 4 * (k : ℝ) * (2 * S + 1))
    (hf_mom : ∀ j, ∫⁻ ω, ENNReal.ofReal (f j ω ^ pR) ∂P ≤ ENNReal.ofReal (2 * S)) :
    P (⋃ j : Fin k, {ω | R < f j ω}) ≤ ENNReal.ofReal (1 / 4) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hj_le : ∀ j : Fin k, P {ω | R < f j ω} ≤ ENNReal.ofReal (1 / (4 * (k : ℝ))) :=
      fun j ↦ by
    have hsub : {ω | R < f j ω} ⊆
        {ω | ENNReal.ofReal (R ^ pR) ≤ ENNReal.ofReal (f j ω ^ pR)} := fun ω hω ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hR_pos.le (le_of_lt hω) hpR_pos.le)
    have hmeas_norm : Measurable fun ω ↦ ENNReal.ofReal (f j ω ^ pR) :=
      ENNReal.measurable_ofReal.comp ((hf_meas j).pow_const pR)
    have hmarkov := mul_meas_ge_le_lintegral (μ := P) hmeas_norm (ENNReal.ofReal (R ^ pR))
    have hdiv : P {ω | ENNReal.ofReal (R ^ pR) ≤ ENNReal.ofReal (f j ω ^ pR)} ≤
        ENNReal.ofReal (2 * S) / ENNReal.ofReal (R ^ pR) := by
      rw [ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR_pos pR)).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hmarkov.trans (hf_mom j)
    have hquot : ENNReal.ofReal (2 * S) / ENNReal.ofReal (R ^ pR) ≤
        ENNReal.ofReal (1 / (4 * (k : ℝ))) := by
      rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hR_pos pR)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos1 : 0 < 4 * (k : ℝ) * (2 * S + 1) := by positivity
      have hpos2 : 0 < 4 * (k : ℝ) := by positivity
      rw [hRp, div_le_div_iff₀ hpos1 hpos2, one_mul]
      calc 2 * S * (4 * (k : ℝ)) = 4 * (k : ℝ) * (2 * S) := by ring
        _ ≤ 4 * (k : ℝ) * (2 * S + 1) := by gcongr; linarith
    exact (measure_mono hsub).trans (hdiv.trans hquot)
  calc P (⋃ j : Fin k, {ω | R < f j ω})
      ≤ ∑' j : Fin k, P {ω | R < f j ω} := measure_iUnion_le _
    _ = ∑ j : Fin k, P {ω | R < f j ω} := tsum_fintype _
    _ ≤ ∑ _j : Fin k, ENNReal.ofReal (1 / (4 * (k : ℝ))) := Finset.sum_le_sum fun j _ ↦ hj_le j
    _ = ENNReal.ofReal (∑ _j : Fin k, 1 / (4 * (k : ℝ))) :=
        (ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)).symm
    _ = ENNReal.ofReal (1 / 4) := by
        congr 1
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hk_pos.ne']

private lemma exists_closedBall_tuple_sep_finset
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p < 2)
    {xStar : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hx_norm : ∀ n, ‖xStar n‖ = a n)
    {s : ℝ} (hsum : Summable (fun n ↦ (a n) ^ (-s)))
    (m₀ : ℕ) (hm₀ : ∀ m ≥ m₀, 1 ≤ a m) (k : ℕ) (hk1 : 1 ≤ k)
    (hk_exp : s ≤ (k : ℝ) * (1 - s / p.toReal)) :
    ∃ δ > 0, ∀ N : ℕ, ∃ y : Fin k → lp (fun _ : ℕ ↦ ℝ) p,
      (∀ j, ‖y j‖ ≤ 1) ∧ ∀ m, m₀ ≤ m → m < N → ∃ j, δ ≤ |xStar m (y j)| := by
  have hp_ne_top : p ≠ ⊤ := (hp2.trans (by norm_num)).ne
  let pR : ℝ := p.toReal
  have hpR1 : 1 < pR := by
    simpa [pR] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_ne_top).mpr hp1
  have hpR2 : pR < 2 := by
    simpa [pR] using (ENNReal.toReal_lt_toReal hp_ne_top (by norm_num)).mpr hp2
  have hpR_pos : 0 < pR := zero_lt_one.trans hpR1
  let q : ℝ≥0∞ := p.conjExponent
  have hq1 : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq_ne_top : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  choose z hz_norm hz_pair using fun m ↦
    dual_extremal_unit_lp hp_ne_top hq_ne_top (ha m) (xStar m) (hx_norm m)
  let S : ℝ := ∑' n, (a n) ^ (-s)
  have hS_nn : 0 ≤ S := tsum_nonneg fun n ↦ Real.rpow_nonneg (ha n).le _
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  let R : ℝ := (4 * (k : ℝ) * (2 * S + 1)) ^ (1 / pR)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hRp : R ^ pR = 4 * (k : ℝ) * (2 * S + 1) := by
    dsimp only [R]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpR_pos.ne', Real.rpow_one]
  let C₀ : ℝ := 2 / √(2 * π)
  have hC₀_pos : 0 < C₀ := div_pos two_pos (Real.sqrt_pos.mpr (by positivity))
  let ε : ℝ := (1 / (4 * (S + 1))) ^ (1 / (k : ℝ)) / C₀
  have hε_pos : 0 < ε := div_pos (Real.rpow_pos_of_pos (by positivity) _) hC₀_pos
  have hC₀ε_pow : (C₀ * ε) ^ k = 1 / (4 * (S + 1)) := by
    have hmul : C₀ * ε = (1 / (4 * (S + 1))) ^ (1 / (k : ℝ)) := by
      dsimp only [ε]
      field_simp [hC₀_pos.ne']
    rw [hmul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  refine ⟨ε / R, div_pos hε_pos hR_pos, fun N ↦ ?_⟩
  rcases le_or_gt N m₀ with hN | hN
  · refine ⟨fun _ ↦ 0, fun _ ↦ by simp, fun m hm1 hm2 ↦ absurd (hm1.trans_lt hm2) hN.not_gt⟩
  let M : ℕ := N - m₀
  let idx : Fin M → ℕ := fun i ↦ m₀ + i.1
  let w : Fin M → ℝ := fun i ↦ (a (idx i)) ^ (-s / pR)
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ Real.rpow_nonneg (ha _).le _
  have hidx_inj : Function.Injective idx := fun i j hij ↦ Fin.ext (by
    have : m₀ + i.1 = m₀ + j.1 := hij
    omega)
  have hsum_w : ∑ i : Fin M, (w i) ^ pR ≤ S := by
    have hw_rpow : ∀ i, (w i) ^ pR = (a (idx i)) ^ (-s) := fun i ↦ by
      dsimp only [w]
      rw [← Real.rpow_mul (ha _).le, div_mul_cancel₀ _ hpR_pos.ne']
    calc ∑ i : Fin M, (w i) ^ pR
        = ∑ i : Fin M, (a (idx i)) ^ (-s) := Finset.sum_congr rfl fun i _ ↦ hw_rpow i
      _ = ∑ n ∈ Finset.univ.image idx, (a n) ^ (-s) := by
          symm
          exact Finset.sum_image fun i _ j _ hij ↦ hidx_inj hij
      _ ≤ S := hsum.sum_le_tsum (Finset.univ.image idx) fun n _ ↦ Real.rpow_nonneg (ha n).le _
  let Ω₀ := Fin M → ℝ
  let μ₀ : Measure Ω₀ := Measure.pi (fun _ : Fin M ↦ gaussianReal 0 1)
  let Ω := Fin k → Ω₀
  let P : Measure Ω := Measure.pi (fun _ : Fin k ↦ μ₀)
  let G : Fin k → Fin M → Ω → ℝ := fun j i ω ↦ ω j i
  have hG_meas : ∀ j i, Measurable (G j i) := fun j i ↦
    (measurable_pi_apply i).comp (measurable_pi_apply j)
  let Y : Fin k → Ω → lp (fun _ : ℕ ↦ ℝ) p := fun j ω ↦
    ∑ i : Fin M, (w i * G j i ω) • z (idx i)
  let E₁ : Set Ω := ⋃ j : Fin k, {ω | R < ‖Y j ω‖}
  have hE₁_le : P E₁ ≤ ENNReal.ofReal (1 / 4) := by
    refine markov_rpow_union_le hk1 hpR_pos (fun j ω ↦ ‖Y j ω‖)
      (fun j ↦ (by fun_prop : Continuous (Y j)).norm.measurable) hS_nn hR_pos hRp fun j ↦ ?_
    exact (lintegral_lp_sum_gaussian_le hpR_pos hpR2 (G j) (hG_meas j)
      (pi_gaussianReal_coord_hasLaw j) (pi_gaussianReal_coord_iIndepFun j) w hw_nn
      (fun i ↦ z (idx i)) (fun i ↦ hz_norm (idx i))).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_w zero_le_two))
  let E₂ : Set Ω := ⋃ i₀ : Fin M, {ω | ∀ j : Fin k, |xStar (idx i₀) (Y j ω)| < ε}
  have hE₂_le : P E₂ ≤ ENNReal.ofReal (1 / 4) := by
    have hi₀_le : ∀ i₀ : Fin M,
        P {ω | ∀ j : Fin k, |xStar (idx i₀) (Y j ω)| < ε} ≤
          ENNReal.ofReal ((C₀ * ε) ^ k * (a (idx i₀)) ^ (-s)) := fun i₀ ↦ by
      have hσ_pos : 0 < (a (idx i₀)) ^ (1 - s / pR) := Real.rpow_pos_of_pos (ha _) _
      have hσ_eq : w i₀ * xStar (idx i₀) (z (idx i₀)) = (a (idx i₀)) ^ (1 - s / pR) := by
        dsimp only [w]
        rw [hz_pair (idx i₀), mul_comm]
        nth_rw 1 [← Real.rpow_one (a (idx i₀))]
        rw [← Real.rpow_add (ha _), neg_div, sub_eq_add_neg]
      have hsb := meas_forall_abs_lt_gaussian_le P rfl G hG_meas
        (fun j ↦ pi_gaussianReal_coord_hasLaw j) (fun j ↦ pi_gaussianReal_coord_iIndepFun j)
        (fun _ _ _ ↦ rfl) (xStar (idx i₀)) w (fun i ↦ z (idx i)) i₀ hσ_pos hσ_eq hε_pos
      refine hsb.trans (ENNReal.ofReal_le_ofReal ?_)
      have hdiv_eq : C₀ * ε / (a (idx i₀)) ^ (1 - s / pR) =
          C₀ * ε * (a (idx i₀)) ^ (-(1 - s / pR)) := by
        rw [div_eq_mul_inv, Real.rpow_neg (ha _).le]
      change ((C₀ * ε / (a (idx i₀)) ^ (1 - s / pR)) ^ k) ≤ (C₀ * ε) ^ k * (a (idx i₀)) ^ (-s)
      rw [hdiv_eq, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (ha _).le]
      refine Real.rpow_le_rpow_of_exponent_le (hm₀ _ (Nat.le_add_right _ _)) ?_
      linarith
    have hnn_rhs : ∀ i₀ ∈ (Finset.univ : Finset (Fin M)),
        0 ≤ (C₀ * ε) ^ k * (a (idx i₀)) ^ (-s) := fun i₀ _ ↦
      mul_nonneg (pow_nonneg (mul_nonneg hC₀_pos.le hε_pos.le) _) (Real.rpow_nonneg (ha _).le _)
    calc P E₂ ≤ ∑' i₀ : Fin M, P {ω | ∀ j : Fin k, |xStar (idx i₀) (Y j ω)| < ε} :=
          measure_iUnion_le _
      _ = ∑ i₀ : Fin M, P {ω | ∀ j : Fin k, |xStar (idx i₀) (Y j ω)| < ε} := tsum_fintype _
      _ ≤ ∑ i₀ : Fin M, ENNReal.ofReal ((C₀ * ε) ^ k * (a (idx i₀)) ^ (-s)) :=
          Finset.sum_le_sum fun i₀ _ ↦ hi₀_le i₀
      _ = ENNReal.ofReal (∑ i₀ : Fin M, (C₀ * ε) ^ k * (a (idx i₀)) ^ (-s)) :=
          (ENNReal.ofReal_sum_of_nonneg hnn_rhs).symm
      _ ≤ ENNReal.ofReal (1 / 4) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum, hC₀ε_pow]
          have hsum_idx : ∑ i₀ : Fin M, (a (idx i₀)) ^ (-s) ≤ S := by
            calc ∑ i₀ : Fin M, (a (idx i₀)) ^ (-s)
                = ∑ n ∈ Finset.univ.image idx, (a n) ^ (-s) := by
                  symm
                  exact Finset.sum_image fun i _ j _ hij ↦ hidx_inj hij
              _ ≤ S := hsum.sum_le_tsum _ fun n _ ↦ Real.rpow_nonneg (ha n).le _
          calc 1 / (4 * (S + 1)) * ∑ i₀ : Fin M, (a (idx i₀)) ^ (-s)
              ≤ 1 / (4 * (S + 1)) * S := mul_le_mul_of_nonneg_left hsum_idx (by positivity)
            _ ≤ 1 / 4 := by
                rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith [hS_nn]
  have hlt_one : P (E₁ ∪ E₂) < 1 := calc
    P (E₁ ∪ E₂) ≤ P E₁ + P E₂ := measure_union_le E₁ E₂
    _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := add_le_add hE₁_le hE₂_le
    _ = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
    _ < ENNReal.ofReal 1 := ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
    _ = 1 := ENNReal.ofReal_one
  have hne : (E₁ ∪ E₂)ᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    rw [h, measure_univ] at hlt_one
    exact lt_irrefl (1 : ℝ≥0∞) hlt_one
  obtain ⟨ω, hω⟩ := hne
  have hω₁ : ∀ j : Fin k, ‖Y j ω‖ ≤ R := fun j ↦ by
    by_contra hgt
    push Not at hgt
    exact hω (Or.inl (Set.mem_iUnion.mpr ⟨j, hgt⟩))
  have hω₂ : ∀ i₀ : Fin M, ∃ j : Fin k, ε ≤ |xStar (idx i₀) (Y j ω)| := fun i₀ ↦ by
    by_contra hlt
    push Not at hlt
    exact hω (Or.inr (Set.mem_iUnion.mpr ⟨i₀, hlt⟩))
  refine ⟨fun j ↦ R⁻¹ • Y j ω, fun j ↦ ?_, fun m hm1 hm2 ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR_pos).le]
    calc R⁻¹ * ‖Y j ω‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left (hω₁ j) (inv_pos.mpr hR_pos).le
      _ = 1 := inv_mul_cancel₀ hR_pos.ne'
  · let i₀ : Fin M := ⟨m - m₀, Nat.sub_lt_sub_right hm1 hm2⟩
    obtain ⟨j, hj⟩ := hω₂ i₀
    refine ⟨j, ?_⟩
    have hidx_eq : idx i₀ = m := Nat.add_sub_of_le hm1
    rw [hidx_eq] at hj
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hR_pos), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hj hR_pos.le

private lemma not_clusterPt_of_exists_closedBall_tuple_sep_finset
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p < 2)
    {xStar : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) p)}
    (hcl : ClusterPt (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) p))
      (Filter.map (fun n ↦ StrongDual.toWeakDual (xStar n)) Filter.atTop))
    {m₀ k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hfin : ∀ N : ℕ, ∃ y : Fin k → lp (fun _ : ℕ ↦ ℝ) p,
      (∀ j, ‖y j‖ ≤ 1) ∧ ∀ m, m₀ ≤ m → m < N → ∃ j, δ ≤ |xStar m (y j)|) :
    False := by
  classical
  have hp_ne_top : p ≠ ⊤ := (hp2.trans (by norm_num)).ne
  let q : ℝ≥0∞ := p.conjExponent
  have hq1 : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq_ne_top : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  let E_p := lp (fun _ : ℕ ↦ ℝ) p
  let E_q := lp (fun _ : ℕ ↦ ℝ) q
  let D : E_p ≃ₗᵢ[ℝ] StrongDual ℝ E_q := lp.dualEquiv ℝ ℕ p q hq_ne_top
  let uStar : ℕ → E_q := fun m ↦ (lp.dualEquiv ℝ ℕ q p hp_ne_top).symm (xStar m)
  have hu_pair : ∀ m (y : E_p), xStar m y = (D y) (uStar m) := fun m y ↦ by
    have hx : xStar m = lp.dualEquiv ℝ ℕ q p hp_ne_top (uStar m) :=
      ((lp.dualEquiv ℝ ℕ q p hp_ne_top).apply_symm_apply (xStar m)).symm
    conv_lhs => rw [hx]
    rw [lp.dualEquiv_apply hp_ne_top, lp.dualEquiv_apply hq_ne_top]
    exact tsum_congr fun k' ↦ mul_comm _ _
  let K₀ : Set (WeakDual ℝ E_q) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E_q) 1
  have hK₀ : IsCompact K₀ := WeakDual.isCompact_closedBall 0 1
  let K : Set (Fin k → WeakDual ℝ E_q) := Set.pi Set.univ (fun _ ↦ K₀)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ hK₀
  let F : ℕ → Set (Fin k → WeakDual ℝ E_q) := fun t ↦
    ⋃ j : Fin k, {w | δ ≤ |(w j) (uStar (m₀ + t))|}
  have hF_closed : ∀ t : ℕ, IsClosed (F t) := fun t ↦ by
    refine isClosed_iUnion_of_finite fun j ↦ ?_
    have hcont : Continuous fun w : Fin k → WeakDual ℝ E_q ↦ |(w j) (uStar (m₀ + t))| :=
      continuous_abs.comp ((WeakDual.eval_continuous (uStar (m₀ + t))).comp (continuous_apply j))
    exact isClosed_Ici.preimage hcont
  have hFIP : ∀ u : Finset ℕ, (K ∩ ⋂ t ∈ u, F t).Nonempty := fun u ↦ by
    let N : ℕ := m₀ + (u.sup id + 1)
    obtain ⟨y, hy_norm, hy_sep⟩ := hfin N
    let w : Fin k → WeakDual ℝ E_q := fun j ↦ StrongDual.toWeakDual (D (y j))
    refine ⟨w, fun j _ ↦ ?_, ?_⟩
    · simp only [K₀, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, w,
        StrongDual.toStrongDual_toWeakDual, D.norm_map]
      exact hy_norm j
    · refine Set.mem_iInter₂.mpr fun t ht ↦ Set.mem_iUnion.mpr ?_
      have hmt_lt : m₀ + t < N := by
        have hle : t ≤ u.sup id := Finset.le_sup (f := id) ht
        dsimp only [N]
        omega
      obtain ⟨j, hj⟩ := hy_sep (m₀ + t) (Nat.le_add_right _ _) hmt_lt
      refine ⟨j, ?_⟩
      simpa only [Set.mem_ofPred_eq, w, StrongDual.toWeakDual_apply, ← hu_pair] using hj
  obtain ⟨w, hwK, hwF⟩ := hK.inter_iInter_nonempty F hF_closed hFIP
  let y : Fin k → E_p := fun j ↦ D.symm (WeakDual.toStrongDual (w j))
  have hy_all : ∀ m ≥ m₀, ∃ j : Fin k, δ ≤ |xStar m (y j)| := fun m hm ↦ by
    have hmem : w ∈ F (m - m₀) := Set.mem_iInter.mp hwF (m - m₀)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    refine ⟨j, ?_⟩
    have hm_eq : m₀ + (m - m₀) = m := Nat.add_sub_of_le hm
    rw [hm_eq, Set.mem_ofPred_eq] at hj
    simpa only [y, hu_pair, D.apply_symm_apply, WeakDual.toStrongDual_apply] using hj
  rw [weakDualClusterPt_zero_iff_forall_finset_lt] at hcl
  obtain ⟨m, hm_ge, hm_lt⟩ := hcl (Finset.univ.image y) δ hδ m₀
  obtain ⟨j, hj⟩ := hy_all m hm_ge
  have hlt := hm_lt (y j) (Finset.mem_image_of_mem y (Finset.mem_univ j))
  rw [StrongDual.toWeakDual_apply] at hlt
  linarith

/-- **Shkarin's obstruction for `1 < p < 2`**:
if `1 < p < 2` and `a : ℕ → ℝ` is `(w^*, ℓ_p^*)`-acceptable, then `∑ n, (a n) ^ (-s) = ∞`
for every `s` with `1 < s < p`. -/
theorem not_summable_rpow_neg_of_isWeakStarAcceptable_lp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p < 2)
    {a : ℕ → ℝ} (hacc : IsWeakStarAcceptable (lp (fun _ : ℕ ↦ ℝ) p) a) :
    ∀ s : ℝ, 1 < s → s < p.toReal → ¬ Summable (fun n ↦ (a n) ^ (-s)) := by
  intro s hs1 hsp hsum
  obtain ⟨ha, xStar, hx_norm, hx_cl⟩ := isWeakStarAcceptable_iff.mp hacc
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hp_ne_top : p ≠ ⊤ := (hp2.trans (by norm_num)).ne
  have hpR_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_ne_top
  obtain ⟨m₀, hm₀_rpow⟩ :=
    (hsum.tendsto_atTop_zero.eventually (eventually_le_nhds zero_lt_one)).exists_forall_of_atTop
  have hm₀ : ∀ m ≥ m₀, 1 ≤ a m := fun m hm ↦ by
    by_contra hlt
    push Not at hlt
    have hrpow_lt : (a m) ^ s < 1 := Real.rpow_lt_one (ha m).le hlt hs0
    have hrpow_pos : 0 < (a m) ^ s := Real.rpow_pos_of_pos (ha m) s
    have hgt : 1 < (a m) ^ (-s) := by
      rw [Real.rpow_neg (ha m).le]
      exact (one_lt_inv₀ hrpow_pos).mpr hrpow_lt
    linarith [hm₀_rpow m hm]
  have hdiff_pos : 0 < 1 - s / p.toReal := sub_pos.mpr ((div_lt_one hpR_pos).mpr hsp)
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (s / (1 - s / p.toReal))
  let k : ℕ := max k₀ 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hk_exp : s ≤ (k : ℝ) * (1 - s / p.toReal) := by
    have hk₀_le : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    have h1 : s / (1 - s / p.toReal) < (k : ℝ) := hk₀.trans_le hk₀_le
    exact (div_lt_iff₀ hdiff_pos).mp h1 |>.le
  obtain ⟨δ, hδ, hfin⟩ := exists_closedBall_tuple_sep_finset hp1 hp2 ha hx_norm hsum
    m₀ hm₀ k hk1 hk_exp
  exact not_clusterPt_of_exists_closedBall_tuple_sep_finset hp1 hp2 hx_cl hδ hfin

/-- Real-exponent version of `not_summable_rpow_neg_of_isWeakStarAcceptable_lp`. -/
theorem not_summable_rpow_neg_of_isWeakStarAcceptable_lp_ofReal
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1.le⟩
    ∀ {a : ℕ → ℝ}, IsWeakStarAcceptable (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) a →
      ∀ s : ℝ, 1 < s → s < p → ¬ Summable (fun n ↦ (a n) ^ (-s)) := by
  intro _ a hacc s hs1 hsp
  have hp0 : 0 ≤ p := zero_le_one.trans hp1.le
  have hp1' : 1 < ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < p)).mpr hp1
  have hp2' : ENNReal.ofReal p < 2 := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hp2
  have hsp' : s < (ENNReal.ofReal p).toReal := by rwa [ENNReal.toReal_ofReal hp0]
  exact not_summable_rpow_neg_of_isWeakStarAcceptable_lp hp1' hp2' hacc s hs1 hsp'

/-- Extended `1 ≤ s < p` version of Shkarin's obstruction (`\label{theorE*=ell_p++}` together with
Keith Ball's plank theorem at `s = 1`), for Section 3 applications. -/
theorem not_summable_rpow_neg_of_isWeakStarAcceptable_lp_of_le
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p < 2)
    {a : ℕ → ℝ} (hacc : IsWeakStarAcceptable (lp (fun _ : ℕ ↦ ℝ) p) a) :
    ∀ s : ℝ, 1 ≤ s → s < p.toReal → ¬ Summable (fun n ↦ (a n) ^ (-s)) := by
  intro s hs1 hsp
  rcases eq_or_lt_of_le hs1 with rfl | hs_gt
  · have hball := not_summable_inv_of_isWeakStarAcceptable hacc
    simpa [Real.rpow_neg_one] using hball
  exact not_summable_rpow_neg_of_isWeakStarAcceptable_lp hp1 hp2 hacc s hs_gt hsp

end ShkarinGaussian

/-! ### 3. The `p > 2` separation remark and concrete `ℓ_p` witnesses -/

section SeparationAndWitnesses

private lemma not_finiteDimensional_lp_nat {p : ℝ≥0∞} :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) p) := by
  intro hfin
  let n : ℕ := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) p) + 1
  have hli : LinearIndependent ℝ
      (fun i : Fin n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) p i.1 (1 : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum_eval : ∀ (s : Finset (Fin n)) (j : Fin n),
        (∑ k ∈ s, g k • lp.single (E := fun _ : ℕ ↦ ℝ) p k.1 (1 : ℝ)) j.1 =
          if j ∈ s then g j else 0 := by
      intro s j
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k t hk ih =>
        rw [Finset.sum_insert hk]
        change (g k • lp.single (E := fun _ : ℕ ↦ ℝ) p k.1 (1 : ℝ)) j.1 +
            (∑ m ∈ t, g m • lp.single (E := fun _ : ℕ ↦ ℝ) p m.1 (1 : ℝ)) j.1 = _
        rw [ih, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
        by_cases hjk : j = k
        · subst hjk
          simp [hk]
        · have hval : j.1 ≠ k.1 := fun hval ↦ hjk (Fin.ext hval)
          simp [hjk, hval]
    have h := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) p ↦ x i.1) hg
    rw [hsum_eval Finset.univ i] at h
    simpa using h
  have hle : Fintype.card (Fin n) ≤ Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) p) :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

private lemma not_summable_nat_succ_inv' : ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
  have h :=
    mt (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).mp Real.not_summable_natCast_inv
  simpa only [Nat.cast_add, Nat.cast_one] using h

private lemma summable_nat_succ_rpow_neg {r : ℝ} (hr : 1 < r) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-r)) := by
  have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ r)⁻¹) := Real.summable_nat_rpow_inv.mpr hr
  have h' : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ r)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  exact h'.congr fun n ↦ (Real.rpow_neg (by positivity) r).symm

/-- **`p > 2` separation remark** (Section 2): for every `2 < p < ∞`, there exists a positive
sequence `a` that is `(w^*, ℓ_p^*)`-acceptable even though `∑ n, (a n) ^ (-p)` converges. -/
theorem exists_isWeakStarAcceptable_lp_and_summable_rpow_neg
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p) (hp_top : p ≠ ⊤) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧
      IsWeakStarAcceptable (lp (fun _ : ℕ ↦ ℝ) p) a ∧
      Summable (fun n ↦ (a n) ^ (-p.toReal)) := by
  let a : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) + 1)
  have ha : ∀ n, 0 < a n := fun n ↦ Real.sqrt_pos.mpr (by positivity)
  refine ⟨a, ha, ?_, ?_⟩
  · refine isWeakStarAcceptable_of_not_summable_sq_inv not_finiteDimensional_lp_nat a ha ?_
    simpa only [a, Real.sq_sqrt (add_nonneg (Nat.cast_nonneg _) zero_le_one)] using
      not_summable_nat_succ_inv'
  · have hpR2 : 2 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal (by norm_num) hp_top).mpr hp2
    have hcongr : (fun n : ℕ ↦ (a n) ^ (-p.toReal)) =
        fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(p.toReal / 2)) := by
      ext n
      dsimp only [a]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rw [hcongr]
    exact summable_nat_succ_rpow_neg (by linarith)

/-- Concrete `p > 2` separation witness: `a n = √(n + 1)` is `(w^*, ℓ_3^*)`-acceptable. -/
theorem isWeakStarAcceptable_lp_three_sqrt_nat_succ :
    let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    IsWeakStarAcceptable (lp (fun _ : ℕ ↦ ℝ) 3)
      (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) := by
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  refine isWeakStarAcceptable_of_not_summable_sq_inv not_finiteDimensional_lp_nat
    (fun n ↦ Real.sqrt ((n : ℝ) + 1)) (fun n ↦ Real.sqrt_pos.mpr (by positivity)) ?_
  simpa only [Real.sq_sqrt (add_nonneg (Nat.cast_nonneg _) zero_le_one)] using
    not_summable_nat_succ_inv'

/-- Concrete `p > 2` summability witness: `∑ n, (√(n + 1)) ^ (-3)` converges. -/
theorem summable_sqrt_nat_succ_rpow_neg_three :
    Summable (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) + 1)) ^ (-(3 : ℝ≥0∞).toReal)) := by
  have hcongr : (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) + 1)) ^ (-(3 : ℝ≥0∞).toReal)) =
      fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    ext n
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hcongr]
  exact summable_nat_succ_rpow_neg (by norm_num)

/-- The canonical coordinate sequence `(√(n + 1) • e n)` does not have `0` as a
`σ(ℓ_{3/2}, ℓ_3)`-cluster point, even though `√(n + 1)` is `(w^*, ℓ_3^*)`-acceptable. -/
theorem not_clusterPt_zero_dualEquiv_lp_three_sqrt_nat_succ :
    let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let : Fact (1 ≤ (3 / 2 : ℝ≥0∞)) := ⟨by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num⟩
    let : (3 / 2 : ℝ≥0∞).HolderConjugate 3 := by
      simpa [ENNReal.ofReal_div_of_pos zero_lt_two] using
        ((by rw [Real.holderConjugate_iff]; norm_num : (3 / 2 : ℝ).HolderConjugate 3).ennrealOfReal)
    ¬ ClusterPt (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 3))
      (Filter.map (fun n : ℕ ↦ StrongDual.toWeakDual
        (lp.dualEquiv ℝ ℕ (3 / 2 : ℝ≥0∞) 3 (by norm_num)
          (Real.sqrt ((n : ℝ) + 1) •
            lp.single (E := fun _ : ℕ ↦ ℝ) (3 / 2 : ℝ≥0∞) n (1 : ℝ)))) Filter.atTop) := by
  dsimp only
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let h32 : Fact (1 ≤ (3 / 2 : ℝ≥0∞)) := ⟨by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num⟩
  let hc : (3 / 2 : ℝ≥0∞).HolderConjugate 3 := by
    simpa [ENNReal.ofReal_div_of_pos zero_lt_two] using
      ((by rw [Real.holderConjugate_iff]; norm_num : (3 / 2 : ℝ).HolderConjugate 3).ennrealOfReal)
  let : (3 : ℝ≥0∞).HolderConjugate (3 / 2 : ℝ≥0∞) := hc.symm
  have hiff := clusterPt_zero_dualEquiv_lp_single_iff (p := 3) (q := (3 / 2 : ℝ≥0∞))
    (by norm_num) (ENNReal.div_ne_top (by norm_num) (by norm_num))
    (fun n ↦ Real.sqrt ((n : ℝ) + 1)) (fun n ↦ Real.sqrt_pos.mpr (by positivity))
  exact mt hiff.mp (not_not.mpr summable_sqrt_nat_succ_rpow_neg_three)

/-- Positive witness for `1 < p < 2`: `a n = (n + 1) ^ (2 / 3)` is `(w^*, ℓ_{3/2}^*)`-acceptable.
Note that `∑ (a n)⁻²` converges, so Dvoretzky's `ℓ₂` sufficiency does not apply here. -/
theorem isWeakStarAcceptable_lp_three_halves_rpow_two_thirds :
    let : Fact (1 ≤ ENNReal.ofReal (3 / 2)) := ⟨by norm_num⟩
    IsWeakStarAcceptable (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (3 / 2)))
      (fun n : ℕ ↦ ((n : ℝ) + 1) ^ ((2 : ℝ) / 3)) := by
  dsimp only
  let : Fact (1 ≤ ENNReal.ofReal (3 / 2)) := ⟨by norm_num⟩
  refine isWeakStarAcceptable_lp_ofReal_of_not_summable_rpow_neg (p := 3 / 2)
    (by norm_num) _ (fun n ↦ Real.rpow_pos_of_pos (by positivity) _) ?_
  have hcongr : (fun n : ℕ ↦ (((n : ℝ) + 1) ^ ((2 : ℝ) / 3)) ^ (-(3 / 2 : ℝ))) =
      fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
    ext n
    rw [← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one]
  rw [hcongr]
  exact not_summable_nat_succ_inv'

/-- Negative witness for `1 < p < 2`: `a n = n + 1` is NOT `(w^*, ℓ_{3/2}^*)`-acceptable,
witnessed by `s = 5 / 4 ∈ (1, 3 / 2)` via Shkarin's Proposition 5.3. Note that `∑ (a n)⁻¹ = ∞`,
so Ball's plank obstruction does not apply here. -/
theorem not_isWeakStarAcceptable_lp_three_halves_nat_succ :
    let : Fact (1 ≤ ENNReal.ofReal (3 / 2)) := ⟨by norm_num⟩
    ¬ IsWeakStarAcceptable (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (3 / 2)))
      (fun n : ℕ ↦ (n : ℝ) + 1) := by
  dsimp only
  let : Fact (1 ≤ ENNReal.ofReal (3 / 2)) := ⟨by norm_num⟩
  intro hacc
  have hnot := not_summable_rpow_neg_of_isWeakStarAcceptable_lp_ofReal (p := 3 / 2)
    (by norm_num) (by norm_num) hacc (5 / 4) (by norm_num) (by norm_num)
  exact hnot (summable_nat_succ_rpow_neg (by norm_num))

end SeparationAndWitnesses

end Papers.arxiv_2509_20002
