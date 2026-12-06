module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Beslikas, "Composition Operators
   and Rational Inner Functions II: Boundedness between two different Bergman Spaces",
   arXiv:2509.04366, https://arxiv.org/abs/2509.04366. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.BidiscComposition
public import Papers.arxiv_2509_04366.LojasiewiczBound
public import Papers.arxiv_2509_04366.RationalInner

import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Main Composition Operator Boundedness Theorems on Bidisc Weighted Bergman Spaces

Assembles the Carleson measure criterion (`Complex.bidiscCompOp_bounded_iff_carleson`), automatic
non-constancy for stable polynomials with finite/unique torus zero loci (`RationalInner`),
uniform-in-$\zeta$ Łojasiewicz lower bounds (`LojasiewiczBound`), and boundary-product volume
bounds with logarithmic absorption (`VolumeEstimate`) to prove the main theorem and Section 3
examples of `arXiv:2509.04366`:

* `Papers.arxiv_2509_04366.lemma_carleson_criterion`:
  faithful restatement of Lemma 2.1 (`Complex.bidiscCompOp_bounded_iff_carleson`) in
  `namespace Papers.arxiv_2509_04366`.
* `Papers.arxiv_2509_04366.weightedBidiscMeasure_bidiscCarlesonBox_eq_top_of_le_neg_one`,
  `Papers.arxiv_2509_04366.bidiscWeightedBergmanSpace_eq_zero_of_le_neg_one`:
  degeneracy of the literal weighted area integral definition for $a \le -1$.
* `Papers.arxiv_2509_04366.theorem_bounded_of_finite_torusZeros`,
  `Papers.arxiv_2509_04366.theorem_bounded`:
  main boundedness theorem (Theorem 2.5): for polynomials $p_1, p_2$ stable on
  $\mathbb{D}^2$ having finitely many (in particular, a unique) zeros on $\mathbb{T}^2$, there
  exists $q > 0$ such that
  $C_\Phi : A^2_{\beta/(2q) - 2}(\mathbb{D}^2) \to A^2_\beta(\mathbb{D}^2)$ is bounded for all
  $\beta > 2q$, where $\Phi = (\widetilde{p}_1/p_1, \widetilde{p}_2/p_2)$.
* `Papers.arxiv_2509_04366.kneseRif_sub_torus_lower`,
  `Papers.arxiv_2509_04366.theorem_knese_diagonal_bounded`,
  `Papers.arxiv_2509_04366.twistedKneseRif_sub_torus_lower`,
  `Papers.arxiv_2509_04366.theorem_twistedKnesePair_bounded`:
  explicit Łojasiewicz exponent $q = 2$ via Knese's sum-of-squares formula and rotational
  invariance, proving boundedness of $C_{(\varphi, \varphi)}$ and $C_{\Phi_{A, B}}$ from
  $A^2_{\beta/4 - 2}(\mathbb{D}^2)$ to $A^2_\beta(\mathbb{D}^2)$ for all $\beta > 4$ and
  $A, B \in \mathbb{T}$ (Section 3, lines 103–108), plus non-vacuous joint instantiations.

## Source correspondence

* `main.tex` (`arXiv:2509.04366`):
  - Section 1 (`Introduction`, lines 30, 33) and Section 2, Lemma 2.1 (lines 43–47):
    `lemma_carleson_criterion`,
    `weightedBidiscMeasure_bidiscCarlesonBox_eq_top_of_le_neg_one`,
    `bidiscWeightedBergmanSpace_eq_zero_of_le_neg_one`.
  - Section 2, Theorem 2.5 (lines 72–100):
    `theorem_bounded_of_finite_torusZeros`, `theorem_bounded`.
  - Section 3 (`Comments`, lines 103–108): `kneseRif_sub_torus_lower`,
    `theorem_knese_diagonal_bounded`, `twistedKneseRif_sub_torus_lower`,
    `theorem_twistedKnesePair_bounded`, and `joint_nonvacuity_example`.

## Formalization Notes

* Section 1 (`main.tex` lines 30, 33) writes $a \ge -1$ (and $\beta \ge -1$), using $a = -1$ as
  limit notation for the Hardy space $H^2(\mathbb{D}^2)$, whereas `main.tex` line 43 states
  $a, \beta > 0$ and Theorem 2.5 (`main.tex` lines 72, 99) only uses
  $a = \beta/(2q) - 2 > -1$. Under the literal weighted area integral definition of Section 1
  (`Complex.BidiscWeightedBergmanSpace 2 a` and `Complex.weightedBidiscMeasure a`), every weight
  $a \le -1$ makes $A^2_a(\mathbb{D}^2) = \{0\}$
  (`bidiscWeightedBergmanSpace_eq_zero_of_le_neg_one`) and gives every Carleson box infinite measure
  (`weightedBidiscMeasure_bidiscCarlesonBox_eq_top_of_le_neg_one`), so `lemma_carleson_criterion`
  requires `[Fact (-1 < a)]` (`-1 < a`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_04366

open Filter MeasureTheory Metric MvPolynomial Set Topology
open scoped ENNReal Real

/-! ### Carleson Measure Criterion (Lemma 2.1) -/

private lemma weightedBidiscMeasure_inter_bidisc (β : ℝ) (A : Set (ℂ × ℂ)) :
    Complex.weightedBidiscMeasure β A =
      Complex.weightedBidiscMeasure β (A ∩ Complex.bidisc) := by
  have hzero : Complex.weightedBidiscMeasure β Complex.bidiscᶜ = 0 :=
    ae_iff.mp (Complex.ae_mem_bidisc_weightedBidiscMeasure β)
  apply le_antisymm
  · calc Complex.weightedBidiscMeasure β A
        ≤ Complex.weightedBidiscMeasure β ((A ∩ Complex.bidisc) ∪ Complex.bidiscᶜ) :=
          measure_mono fun x hx ↦ by
            by_cases hB : x ∈ Complex.bidisc
            · exact Or.inl ⟨hx, hB⟩
            · exact Or.inr hB
      _ ≤ Complex.weightedBidiscMeasure β (A ∩ Complex.bidisc) +
            Complex.weightedBidiscMeasure β Complex.bidiscᶜ := measure_union_le _ _
      _ = Complex.weightedBidiscMeasure β (A ∩ Complex.bidisc) := by rw [hzero, add_zero]
  · exact measure_mono Set.inter_subset_left

/-- **Lemma 2.1** (`main.tex`, lines 44–47): for any holomorphic self-map
$\Phi : \mathbb{D}^2 \to \mathbb{D}^2$ and weights $a > -1$, $\beta \in \mathbb{R}$, the
composition operator $C_\Phi : A^2_a(\mathbb{D}^2) \to A^2_\beta(\mathbb{D}^2)$ is bounded if and
only if there exists $C > 0$ such that
$V_\beta(\Phi^{-1}(S(\zeta, \delta))) \le C V_a(S(\zeta, \delta))$ for all $\zeta \in \mathbb{T}^2$
and $\delta \in (0, 2)^2$. -/
theorem lemma_carleson_criterion (a β : ℝ) [Fact (-1 < a)]
    {Φ : ℂ × ℂ → ℂ × ℂ} (hΦ_diff : DifferentiableOn ℂ Φ Complex.bidisc)
    (hΦ_maps : MapsTo Φ Complex.bidisc Complex.bidisc) :
    Complex.IsBoundedBidiscCompOp a β Φ ↔
      ∃ C : ℝ, 0 < C ∧
        ∀ ζ ∈ Complex.distinguishedBoundary, ∀ δ : ℝ × ℝ,
          δ.1 ∈ Ioo (0 : ℝ) 2 → δ.2 ∈ Ioo (0 : ℝ) 2 →
            Complex.weightedBidiscMeasure β (Φ ⁻¹' Complex.bidiscCarlesonBox ζ δ) ≤
              ENNReal.ofReal C * Complex.weightedBidiscMeasure a (Complex.bidiscCarlesonBox ζ δ) :=
  Complex.bidiscCompOp_bounded_iff_carleson a β hΦ_diff hΦ_maps

private lemma lintegral_one_sub_inv_eq_top {η : ℝ} (hη0 : 0 < η) (_hη1 : η ≤ 1) :
    ∫⁻ r in Ioo (1 - η) 1, ENNReal.ofReal (1 / (1 - r)) = ⊤ := by
  let s : ℕ → Set ℝ := fun k ↦ Ioo (1 - η * (1 / 2 : ℝ) ^ k) (1 - η * (1 / 2 : ℝ) ^ (k + 1))
  have hs_meas : ∀ k : ℕ, MeasurableSet (s k) := fun _ ↦ measurableSet_Ioo
  have hs_sub : ∀ k : ℕ, s k ⊆ Ioo (1 - η) 1 := fun k r hr ↦ by
    have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hpow_pos : 0 < η * (1 / 2 : ℝ) ^ (k + 1) := by positivity
    refine ⟨?_, by linarith [hr.2]⟩
    have h1 : 1 - η ≤ 1 - η * (1 / 2 : ℝ) ^ k := by nlinarith
    linarith [hr.1]
  have hs_disj : Set.PairwiseDisjoint (univ : Set ℕ) s := fun i _ j _ hij ↦ by
    rcases hij.lt_or_gt with hlt | hlt
    · refine Set.disjoint_left.mpr fun r hri hrj ↦ ?_
      have hpow : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (i + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
      have hle : 1 - η * (1 / 2 : ℝ) ^ (i + 1) ≤ 1 - η * (1 / 2 : ℝ) ^ j := by nlinarith
      linarith [hri.2, hrj.1]
    · refine Set.disjoint_right.mpr fun r hrj hri ↦ ?_
      have hpow : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ (j + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
      have hle : 1 - η * (1 / 2 : ℝ) ^ (j + 1) ≤ 1 - η * (1 / 2 : ℝ) ^ i := by nlinarith
      linarith [hrj.2, hri.1]
  have hs_piece : ∀ k : ℕ, ENNReal.ofReal (1 / 2) ≤
      ∫⁻ r in s k, ENNReal.ofReal (1 / (1 - r)) := fun k ↦ by
    have hlen : volume (s k) = ENNReal.ofReal (η * (1 / 2 : ℝ) ^ (k + 1)) := by
      rw [Real.volume_Ioo]
      congr 1
      ring
    have hconst : ENNReal.ofReal (1 / 2) =
        ∫⁻ _ in s k, ENNReal.ofReal (1 / (η * (1 / 2 : ℝ) ^ k)) := by
      rw [setLIntegral_const, hlen, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hk_ne : η * (1 / 2 : ℝ) ^ k ≠ 0 := by positivity
      rw [pow_succ]
      field_simp [hk_ne]
    rw [hconst]
    refine setLIntegral_mono' (hs_meas k) fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
    have h1r_pos : 0 < 1 - r := by
      have hp : 0 < η * (1 / 2 : ℝ) ^ (k + 1) := by positivity
      linarith [hr.2]
    have h1r_lt : 1 - r < η * (1 / 2 : ℝ) ^ k := by linarith [hr.1]
    exact one_div_le_one_div_of_le h1r_pos h1r_lt.le
  have hge_nat : ∀ N : ℕ, (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤
      ∫⁻ r in Ioo (1 - η) 1, ENNReal.ofReal (1 / (1 - r)) := fun N ↦ by
    have hU : (⋃ k ∈ Finset.range N, s k) ⊆ Ioo (1 - η) 1 :=
      Set.iUnion₂_subset fun k _ ↦ hs_sub k
    calc (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2)
        = ∑ _k ∈ Finset.range N, ENNReal.ofReal (1 / 2) := by simp
      _ ≤ ∑ k ∈ Finset.range N, ∫⁻ r in s k, ENNReal.ofReal (1 / (1 - r)) :=
          Finset.sum_le_sum fun k _ ↦ hs_piece k
      _ = ∫⁻ r in ⋃ k ∈ Finset.range N, s k, ENNReal.ofReal (1 / (1 - r)) := by
          rw [lintegral_biUnion_finset (fun i _ j _ hij ↦ hs_disj (mem_univ i) (mem_univ j) hij)
            (fun k _ ↦ hs_meas k)]
      _ ≤ ∫⁻ r in Ioo (1 - η) 1, ENNReal.ofReal (1 / (1 - r)) := lintegral_mono_set hU
  by_contra hne
  obtain ⟨N, hN⟩ := _root_.exists_nat_gt
    (2 * (∫⁻ r in Ioo (1 - η) 1, ENNReal.ofReal (1 / (1 - r))).toReal)
  have hN_pos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hlt : ∫⁻ r in Ioo (1 - η) 1, ENNReal.ofReal (1 / (1 - r)) <
      (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := by
    have hfin : (∫⁻ r in Ioo (1 - η) 1, ENNReal.ofReal (1 / (1 - r))) =
        ENNReal.ofReal (∫⁻ r in Ioo (1 - η) 1, ENNReal.ofReal (1 / (1 - r))).toReal :=
      (ENNReal.ofReal_toReal hne).symm
    rw [hfin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
  exact hlt.not_ge (hge_nat N)

private lemma weightedDiskAreaMeasure_diskCarlesonBall_eq_top_of_le_neg_one
    {a : ℝ} (ha : a ≤ -1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {δ : ℝ} (hδ0 : 0 < δ) :
    Complex.weightedDiskAreaMeasure a (Complex.diskCarlesonBall ζ δ) = ⊤ := by
  rw [Complex.weightedDiskAreaMeasure_diskCarlesonBall_rot a hζ δ]
  let η : ℝ := min (δ / 4) (1 / 2)
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hη_δ : η ≤ δ / 4 := min_le_left _ _
  have hw_meas : Measurable (fun z : ℂ ↦
      (Complex.diskCarlesonBall 1 δ).indicator
        (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ a)) z) :=
    (((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const
      a).ennreal_ofReal).indicator (Complex.measurableSet_diskCarlesonBall 1 δ)
  have hpolar : Complex.weightedDiskAreaMeasure a (Complex.diskCarlesonBall 1 δ) =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            (Complex.diskCarlesonBall 1 δ).indicator
              (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ a)) (circleMap 0 r θ) := by
    rw [Complex.weightedDiskAreaMeasure_def,
      withDensity_apply _ (Complex.measurableSet_diskCarlesonBall 1 δ),
      ← lintegral_indicator (Complex.measurableSet_diskCarlesonBall 1 δ),
      Complex.lintegral_diskAreaMeasure_eq_polar _ hw_meas]
  have hmem : ∀ r ∈ Ioo (1 - η) 1, ∀ θ ∈ Ioo (-η) η,
      circleMap 0 r θ ∈ Complex.diskCarlesonBall 1 δ := fun r hr θ hθ ↦ by
    have hr0 : 0 < r := by linarith [hr.1, hη1]
    have hcm_norm : ‖circleMap 0 r θ‖ = r := by
      rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hdist1 : ‖circleMap 0 r θ - circleMap 0 1 θ‖ = 1 - r := by
      have hsub : circleMap 0 r θ - circleMap 0 1 θ =
          ((r - 1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [circleMap_zero]
        ring
      rw [hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonpos (by linarith [hr.2])]
      ring
    have hdist2 : ‖circleMap 0 1 θ - 1‖ ≤ |θ| := by
      have hsq : ‖circleMap 0 1 θ - 1‖ ^ 2 = 4 * (Real.sin (θ / 2)) ^ 2 := by
        have hcm : circleMap 0 1 θ - 1 =
            ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
          simp [circleMap_zero, Complex.exp_mul_I]
          ring
        rw [hcm, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.add_im, Complex.ofReal_im, Complex.mul_im, mul_zero, sub_zero, add_zero, zero_add,
          mul_one]
        have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
          have := Real.cos_two_mul (θ / 2)
          have hsin2 : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
            linarith [Real.cos_sq_add_sin_sq (θ / 2)]
          rw [show 2 * (θ / 2) = θ by ring, hsin2] at this
          linarith
        nlinarith
      have hsin_le : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      have hsq_le : 4 * (Real.sin (θ / 2)) ^ 2 ≤ θ ^ 2 := by
        have h1 : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
          simpa only [sq_abs] using sq_le_sq.mpr hsin_le
        linarith
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, ← Real.sqrt_sq (abs_nonneg θ), sq_abs]
      exact Real.sqrt_le_sqrt hsq_le
    have htri : ‖circleMap 0 r θ - 1‖ ≤ (1 - r) + |θ| := by
      have hadd : (circleMap 0 r θ - circleMap 0 1 θ) + (circleMap 0 1 θ - 1) =
          circleMap 0 r θ - 1 := by ring
      calc ‖circleMap 0 r θ - 1‖
          = ‖(circleMap 0 r θ - circleMap 0 1 θ) + (circleMap 0 1 θ - 1)‖ := by rw [hadd]
        _ ≤ ‖circleMap 0 r θ - circleMap 0 1 θ‖ + ‖circleMap 0 1 θ - 1‖ := norm_add_le _ _
        _ ≤ (1 - r) + |θ| := by linarith
    have hlt_δ : ‖circleMap 0 r θ - 1‖ < δ := by
      have h1r : 1 - r < η := by linarith [hr.1]
      have hθa : |θ| < η := abs_lt.mpr ⟨hθ.1, hθ.2⟩
      linarith
    exact Complex.mem_diskCarlesonBall_iff.mpr ⟨by linarith [hcm_norm, hr.2], hlt_δ⟩
  have hr_sub : Ioo (1 - η) 1 ⊆ Ioo (0 : ℝ) 1 := fun r hr ↦ ⟨by linarith [hr.1, hη1], hr.2⟩
  have hθ_sub : Ioo (-η) η ⊆ Ioo (-Real.pi) Real.pi := fun θ hθ ↦ by
    have hpi : (1 / 2 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
    exact ⟨by linarith [hθ.1, hη1, hpi], by linarith [hθ.2, hη1, hpi]⟩
  have hinner_lb : ∀ r ∈ Ioo (1 - η) 1,
      ENNReal.ofReal (η / 2) * ENNReal.ofReal (1 / (1 - r)) ≤
        ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          (Complex.diskCarlesonBall 1 δ).indicator
            (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ a)) (circleMap 0 r θ) := fun r hr ↦ by
    have hr0 : 0 < r := by linarith [hr.1, hη1]
    have hr_half : 1 / 2 ≤ r := by linarith [hr.1, hη1]
    have h1r_pos : 0 < 1 - r := by linarith [hr.2]
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr0, hr.2]
    have h1r2_le1 : 1 - r ^ 2 ≤ 1 := by nlinarith [hr0]
    have hpow_ge : (2 * (1 - r))⁻¹ ≤ (1 - r ^ 2) ^ a := by
      have h1 : (1 - r ^ 2) ^ (-1 : ℝ) ≤ (1 - r ^ 2) ^ a :=
        Real.rpow_le_rpow_of_exponent_ge h1r2_pos h1r2_le1 ha
      have h2 : (1 - r ^ 2) ^ (-1 : ℝ) = (1 - r ^ 2)⁻¹ := Real.rpow_neg_one _
      have h3 : (2 * (1 - r))⁻¹ ≤ (1 - r ^ 2)⁻¹ :=
        inv_anti₀ h1r2_pos (by nlinarith [hr.2])
      linarith
    have hθ_int : ENNReal.ofReal (2 * η) * ENNReal.ofReal ((2 * (1 - r))⁻¹) ≤
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          (Complex.diskCarlesonBall 1 δ).indicator
            (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ a)) (circleMap 0 r θ) := by
      calc ENNReal.ofReal (2 * η) * ENNReal.ofReal ((2 * (1 - r))⁻¹)
          = ∫⁻ _ in Ioo (-η) η, ENNReal.ofReal ((2 * (1 - r))⁻¹) := by
              rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
              congr 2; ring
        _ ≤ ∫⁻ θ in Ioo (-η) η,
              (Complex.diskCarlesonBall 1 δ).indicator
                (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ a)) (circleMap 0 r θ) := by
              refine setLIntegral_mono' measurableSet_Ioo fun θ hθ ↦ ?_
              rw [indicator_of_mem (hmem r hr θ hθ), circleMap_zero, norm_mul,
                Complex.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact ENNReal.ofReal_le_ofReal hpow_ge
        _ ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              (Complex.diskCarlesonBall 1 δ).indicator
                (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ a)) (circleMap 0 r θ) :=
              lintegral_mono_set hθ_sub
    calc ENNReal.ofReal (η / 2) * ENNReal.ofReal (1 / (1 - r))
        = ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (2 * η) * ENNReal.ofReal ((2 * (1 - r))⁻¹)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [h1r_pos.ne']
      _ ≤ ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            (Complex.diskCarlesonBall 1 δ).indicator
              (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ a)) (circleMap 0 r θ) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal hr_half) hθ_int zero_le zero_le
  have htop_rhs :
      ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (η / 2) *
          ∫⁻ r in Ioo (1 - η) 1, ENNReal.ofReal (1 / (1 - r)) ≤
        Complex.weightedDiskAreaMeasure a (Complex.diskCarlesonBall 1 δ) := by
    rw [hpolar, mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ hinner_lb r hr).trans ?_
    exact lintegral_mono_set hr_sub
  have hc_pos : ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (η / 2) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
      (ENNReal.ofReal_pos.mpr (half_pos hη0)).ne'
  rw [lintegral_one_sub_inv_eq_top hη0 (hη1.trans (by norm_num)),
    ENNReal.mul_top hc_pos] at htop_rhs
  exact top_unique htop_rhs

/-- Degeneracy of weighted Carleson box volume for `a ≤ -1`: every product Carleson box
`Complex.bidiscCarlesonBox ζ δ` (`ζ ∈ Complex.distinguishedBoundary`, `δ.1, δ.2 ∈ (0, 2)`) has
infinite `Complex.weightedBidiscMeasure a` measure when `a ≤ -1`. -/
theorem weightedBidiscMeasure_bidiscCarlesonBox_eq_top_of_le_neg_one
    {a : ℝ} (ha : a ≤ -1) {ζ : ℂ × ℂ} (hζ : ζ ∈ Complex.distinguishedBoundary)
    {δ : ℝ × ℝ} (hδ₁ : δ.1 ∈ Ioo (0 : ℝ) 2) (_hδ₂ : δ.2 ∈ Ioo (0 : ℝ) 2) :
    Complex.weightedBidiscMeasure a (Complex.bidiscCarlesonBox ζ δ) = ⊤ := by
  have hζ_norm := Complex.mem_distinguishedBoundary_iff.mp hζ
  have hs : MeasurableSet (Complex.diskCarlesonBall ζ.1 δ.1) :=
    Complex.measurableSet_diskCarlesonBall ζ.1 δ.1
  have ht : MeasurableSet (Complex.diskCarlesonBall ζ.2 δ.2) :=
    Complex.measurableSet_diskCarlesonBall ζ.2 δ.2
  have hw_bidisc : Measurable (fun z : ℂ × ℂ ↦
      ENNReal.ofReal ((1 - ‖z.1‖ ^ 2) ^ a * (1 - ‖z.2‖ ^ 2) ^ a)) :=
    (((continuous_const.sub (continuous_fst.norm.pow 2)).measurable.pow_const a).mul
      ((continuous_const.sub
        (continuous_snd.norm.pow 2)).measurable.pow_const a)).ennreal_ofReal
  have hw1 : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ a)) :=
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const a).ennreal_ofReal
  have hprod : Complex.weightedBidiscMeasure a (Complex.bidiscCarlesonBox ζ δ) =
      Complex.weightedDiskAreaMeasure a (Complex.diskCarlesonBall ζ.1 δ.1) *
        Complex.weightedDiskAreaMeasure a (Complex.diskCarlesonBall ζ.2 δ.2) := by
    rw [Complex.bidiscCarlesonBox_def, Complex.weightedBidiscMeasure_def,
      withDensity_apply _ (hs.prod ht), Complex.bidiscAreaMeasure_def,
      setLIntegral_prod _ hw_bidisc.aemeasurable]
    have hinner : ∀ z₁ : ℂ,
        ∫⁻ z₂ in Complex.diskCarlesonBall ζ.2 δ.2,
            ENNReal.ofReal ((1 - ‖z₁‖ ^ 2) ^ a * (1 - ‖z₂‖ ^ 2) ^ a) ∂Complex.diskAreaMeasure =
          ENNReal.ofReal ((1 - ‖z₁‖ ^ 2) ^ a) *
            Complex.weightedDiskAreaMeasure a (Complex.diskCarlesonBall ζ.2 δ.2) := fun z₁ ↦ by
      have hae : (fun z₂ : ℂ ↦ ENNReal.ofReal ((1 - ‖z₁‖ ^ 2) ^ a * (1 - ‖z₂‖ ^ 2) ^ a)) =ᵐ[
          Complex.diskAreaMeasure.restrict (Complex.diskCarlesonBall ζ.2 δ.2)]
          (fun z₂ : ℂ ↦
            ENNReal.ofReal ((1 - ‖z₁‖ ^ 2) ^ a) * ENNReal.ofReal ((1 - ‖z₂‖ ^ 2) ^ a)) := by
        filter_upwards [ae_restrict_of_ae Complex.ae_mem_ball_diskAreaMeasure] with z₂ hz₂
        rw [Metric.mem_ball, dist_zero_right] at hz₂
        have hp2 : 0 ≤ (1 - ‖z₂‖ ^ 2) ^ a := Real.rpow_nonneg (by nlinarith [norm_nonneg z₂]) _
        rw [mul_comm, ENNReal.ofReal_mul hp2, mul_comm]
      rw [lintegral_congr_ae hae, lintegral_const_mul _ hw1, Complex.weightedDiskAreaMeasure_def,
        withDensity_apply _ ht]
    simp_rw [hinner]
    rw [lintegral_mul_const _ hw1, Complex.weightedDiskAreaMeasure_def, withDensity_apply _ hs]
  rw [hprod, weightedDiskAreaMeasure_diskCarlesonBall_eq_top_of_le_neg_one ha hζ_norm.1 hδ₁.1,
    weightedDiskAreaMeasure_diskCarlesonBall_eq_top_of_le_neg_one ha hζ_norm.2 _hδ₂.1,
    ENNReal.top_mul_top]

/-- Degeneracy of the literal weighted Bergman space for `a ≤ -1`: under the area integral
definition of Section 1 (`main.tex`, line 33), every element of
`Complex.BidiscWeightedBergmanSpace 2 a` with `a ≤ -1` is `0`. -/
theorem bidiscWeightedBergmanSpace_eq_zero_of_le_neg_one {a : ℝ} (ha : a ≤ -1)
    (f : Complex.BidiscWeightedBergmanSpace 2 a) : f = 0 := by
  ext z₀ hz₀
  rw [Complex.BidiscWeightedBergmanSpace.zero_apply]
  by_contra hf_ne
  have hz₀_pair := Complex.mem_bidisc_iff.mp hz₀
  have : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩
  have hel_lt : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂Complex.weightedBidiscMeasure a < ⊤ := by
    have hfin := f.integrable_norm_rpow.2
    rw [HasFiniteIntegral] at hfin
    refine lt_of_eq_of_lt ?_ hfin
    refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.rpow_two]
  have hw_bidisc : Measurable (fun z : ℂ × ℂ ↦
      ENNReal.ofReal ((1 - ‖z.1‖ ^ 2) ^ a * (1 - ‖z.2‖ ^ 2) ^ a)) :=
    (((continuous_const.sub (continuous_fst.norm.pow 2)).measurable.pow_const a).mul
      ((continuous_const.sub
        (continuous_snd.norm.pow 2)).measurable.pow_const a)).ennreal_ofReal
  have hcont : ContinuousOn f Complex.bidisc := f.continuousOn
  have h1 : AEStronglyMeasurable f Complex.bidiscAreaMeasure := by
    rw [← Measure.restrict_eq_self_of_ae_mem Complex.ae_mem_bidisc_bidiscAreaMeasure]
    exact hcont.aestronglyMeasurable Complex.measurableSet_bidisc
  have hmeas_prod : AEMeasurable (fun z : ℂ × ℂ ↦
      ENNReal.ofReal (‖f z‖ ^ 2 * ((1 - ‖z.1‖ ^ 2) ^ a * (1 - ‖z.2‖ ^ 2) ^ a)))
      (Complex.diskAreaMeasure.prod Complex.diskAreaMeasure) := by
    rw [← Complex.bidiscAreaMeasure_def]
    have h2 : Measurable (fun z : ℂ × ℂ ↦ (1 - ‖z.1‖ ^ 2) ^ a * (1 - ‖z.2‖ ^ 2) ^ a) :=
      ((continuous_const.sub (continuous_fst.norm.pow 2)).measurable.pow_const a).mul
        ((continuous_const.sub (continuous_snd.norm.pow 2)).measurable.pow_const a)
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((h1.norm.pow 2).mul h2.aestronglyMeasurable).aemeasurable
  have hprod_lt :
      ∫⁻ z₁ : ℂ, ∫⁻ z₂ : ℂ,
          ENNReal.ofReal (‖f (z₁, z₂)‖ ^ 2 * ((1 - ‖z₁‖ ^ 2) ^ a * (1 - ‖z₂‖ ^ 2) ^ a))
            ∂Complex.diskAreaMeasure ∂Complex.diskAreaMeasure < ⊤ := by
    have hfn_meas : AEMeasurable (fun z : ℂ × ℂ ↦ ENNReal.ofReal (‖f z‖ ^ 2))
        Complex.bidiscAreaMeasure :=
      ENNReal.measurable_ofReal.comp_aemeasurable (h1.norm.pow 2).aemeasurable
    have hwd : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂Complex.weightedBidiscMeasure a =
        ∫⁻ z, ENNReal.ofReal ((1 - ‖z.1‖ ^ 2) ^ a * (1 - ‖z.2‖ ^ 2) ^ a) *
          ENNReal.ofReal (‖f z‖ ^ 2) ∂Complex.bidiscAreaMeasure := by
      rw [Complex.weightedBidiscMeasure_def,
        lintegral_withDensity_eq_lintegral_mul₀ hw_bidisc.aemeasurable hfn_meas]
      simp only [Pi.mul_apply]
    have hae_eq : (fun z : ℂ × ℂ ↦
        ENNReal.ofReal ((1 - ‖z.1‖ ^ 2) ^ a * (1 - ‖z.2‖ ^ 2) ^ a) *
          ENNReal.ofReal (‖f z‖ ^ 2)) =ᵐ[Complex.bidiscAreaMeasure]
        (fun z : ℂ × ℂ ↦
          ENNReal.ofReal (‖f z‖ ^ 2 * ((1 - ‖z.1‖ ^ 2) ^ a * (1 - ‖z.2‖ ^ 2) ^ a))) := by
      filter_upwards [Complex.ae_mem_bidisc_bidiscAreaMeasure] with z hz
      rw [Complex.mem_bidisc_iff] at hz
      have h1 : 0 ≤ (1 - ‖z.1‖ ^ 2) ^ a := Real.rpow_nonneg (by nlinarith [norm_nonneg z.1]) _
      have h2 : 0 ≤ (1 - ‖z.2‖ ^ 2) ^ a := Real.rpow_nonneg (by nlinarith [norm_nonneg z.2]) _
      rw [← ENNReal.ofReal_mul (mul_nonneg h1 h2), mul_comm]
    rw [hwd, lintegral_congr_ae hae_eq, Complex.bidiscAreaMeasure_def,
      lintegral_prod _ hmeas_prod] at hel_lt
    exact hel_lt
  have hae_fin : ∀ᵐ z₁ ∂Complex.diskAreaMeasure,
      ∫⁻ z₂ : ℂ, ENNReal.ofReal (‖f (z₁, z₂)‖ ^ 2 * ((1 - ‖z₁‖ ^ 2) ^ a * (1 - ‖z₂‖ ^ 2) ^ a))
        ∂Complex.diskAreaMeasure < ⊤ :=
    ae_lt_top' (AEMeasurable.lintegral_prod_right' hmeas_prod) hprod_lt.ne
  have hr_ball_pos : ∃ r₁ : ℝ, 0 < r₁ ∧ Metric.ball z₀.1 r₁ ⊆ Metric.ball (0 : ℂ) 1 ∧
      ∀ z₁ ∈ Metric.ball z₀.1 r₁, f (z₁, z₀.2) ≠ 0 := by
    have hcont1 : ContinuousAt (fun z₁ : ℂ ↦ f (z₁, z₀.2)) z₀.1 := by
      have hmap : ContinuousAt (fun z₁ : ℂ ↦ (z₁, z₀.2)) z₀.1 :=
        continuousAt_id.prodMk continuousAt_const
      have hf_at : ContinuousAt f z₀ :=
        f.continuousOn.continuousAt (Complex.isOpen_bidisc.mem_nhds hz₀)
      exact hf_at.comp hmap
    have hmem_nhds : {z₁ : ℂ | z₁ ∈ Metric.ball (0 : ℂ) 1 ∧ f (z₁, z₀.2) ≠ 0} ∈ 𝓝 z₀.1 := by
      change Metric.ball (0 : ℂ) 1 ∩ {z₁ : ℂ | f (z₁, z₀.2) ≠ 0} ∈ 𝓝 z₀.1
      refine Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz₀_pair.1)) ?_
      exact hcont1.preimage_mem_nhds (isOpen_ne.mem_nhds hf_ne)
    obtain ⟨r₁, hr₁, hsub⟩ := Metric.mem_nhds_iff.mp hmem_nhds
    exact ⟨r₁, hr₁, fun z₁ hz₁ ↦ (hsub hz₁).1, fun z₁ hz₁ ↦ (hsub hz₁).2⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub, hr₁_ne⟩ := hr_ball_pos
  have hball_pos : 0 < Complex.diskAreaMeasure (Metric.ball z₀.1 r₁) := by
    rw [Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_left.mpr hr₁_sub]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
      (isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr₁_pos)).ne'
  have hz₁_ex : ∃ z₁ ∈ Metric.ball z₀.1 r₁,
      ∫⁻ z₂ : ℂ, ENNReal.ofReal (‖f (z₁, z₂)‖ ^ 2 * ((1 - ‖z₁‖ ^ 2) ^ a * (1 - ‖z₂‖ ^ 2) ^ a))
        ∂Complex.diskAreaMeasure < ⊤ := by
    by_contra hnone
    push Not at hnone
    have hsub_ae : Metric.ball z₀.1 r₁ ⊆
        {z₁ : ℂ | ¬ ∫⁻ z₂ : ℂ,
          ENNReal.ofReal (‖f (z₁, z₂)‖ ^ 2 * ((1 - ‖z₁‖ ^ 2) ^ a * (1 - ‖z₂‖ ^ 2) ^ a))
            ∂Complex.diskAreaMeasure < ⊤} := fun z₁ hz₁ hlt ↦ (hnone z₁ hz₁).not_gt hlt
    have hzero : Complex.diskAreaMeasure (Metric.ball z₀.1 r₁) = 0 :=
      measure_mono_null hsub_ae (ae_iff.mp hae_fin)
    exact hball_pos.ne' hzero
  obtain ⟨z₁, hz₁_mem, hz₁_lt⟩ := hz₁_ex
  have hz₁_ball : z₁ ∈ Metric.ball (0 : ℂ) 1 := hr₁_sub hz₁_mem
  have hz₁_norm : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁_ball
  have h1z₁_pos : 0 < (1 - ‖z₁‖ ^ 2) ^ a :=
    Real.rpow_pos_of_pos (by nlinarith [norm_nonneg z₁]) a
  let g : ℂ → ℂ := fun w ↦ f (z₁, w)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    f.differentiableOn.comp ((differentiableOn_const z₁).prodMk differentiableOn_id)
      fun _ hw ↦ Complex.mem_bidisc_iff.mpr ⟨hz₁_norm, mem_ball_zero_iff.mp hw⟩
  have hg_ne : g z₀.2 ≠ 0 := hr₁_ne z₁ hz₁_mem
  have hg_lt : ∫⁻ w : ℂ, ENNReal.ofReal (‖g w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ a)
      ∂Complex.diskAreaMeasure < ⊤ := by
    have hconst : ENNReal.ofReal ((1 - ‖z₁‖ ^ 2) ^ a) *
        ∫⁻ w : ℂ, ENNReal.ofReal (‖g w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ a) ∂Complex.diskAreaMeasure =
        ∫⁻ w : ℂ, ENNReal.ofReal
          (‖f (z₁, w)‖ ^ 2 * ((1 - ‖z₁‖ ^ 2) ^ a * (1 - ‖w‖ ^ 2) ^ a))
          ∂Complex.diskAreaMeasure := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ ?_)
      have hw_norm := mem_ball_zero_iff.mp hw
      have hnn : 0 ≤ ‖g w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ a :=
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by nlinarith [norm_nonneg w]) _)
      dsimp only
      rw [← ENNReal.ofReal_mul h1z₁_pos.le]
      congr 1
      ring
    rw [← hconst] at hz₁_lt
    have hc_ne : ENNReal.ofReal ((1 - ‖z₁‖ ^ 2) ^ a) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr h1z₁_pos).ne'
    rcases ENNReal.mul_lt_top_iff.mp hz₁_lt with h | h | h
    · exact h.2
    · exact (hc_ne h).elim
    · exact h ▸ (by simp)
  have hg_int_disk :
      Integrable (fun w : ℂ ↦ ‖g w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ a) Complex.diskAreaMeasure := by
    have haesm : AEStronglyMeasurable (fun w : ℂ ↦ ‖g w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ a)
        Complex.diskAreaMeasure := by
      have h1 : AEStronglyMeasurable g Complex.diskAreaMeasure :=
        Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn hg_diff.continuousOn
      have h2 : Measurable (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ a) :=
        (continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const a
      exact ((h1.norm.pow 2).mul h2.aestronglyMeasurable)
    refine ⟨haesm, ?_⟩
    have hfin : ∫⁻ w : ℂ, ‖‖g w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ a‖ₑ ∂Complex.diskAreaMeasure =
        ∫⁻ w : ℂ, ENNReal.ofReal (‖g w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ a) ∂Complex.diskAreaMeasure := by
      refine lintegral_congr_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ ?_)
      have hw_norm := mem_ball_zero_iff.mp hw
      have hnn : 0 ≤ ‖g w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ a :=
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by nlinarith [norm_nonneg w]) _)
      dsimp only
      rw [Real.eNorm_of_nonneg hnn]
    rw [HasFiniteIntegral, hfin]
    exact hg_lt
  let b : ℂ := -z₀.2
  have hb_lt : ‖b‖ < 1 := by simpa [b] using hz₀_pair.2
  let ψ : ℂ → ℂ := fun w ↦ (w - b) / (1 - (starRingEnd ℂ) b * w)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hb_lt
  have hψ_maps : MapsTo ψ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hb_lt
  have hψ_bij : BijOn ψ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    refine ⟨hψ_maps, (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hb_lt).injOn, ?_⟩
    intro u hu
    refine ⟨(u - (-b)) / (1 - (starRingEnd ℂ) (-b) * u),
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hb_lt) hu, ?_⟩
    simpa [ψ] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
      (a := -b) (by simpa using hb_lt) hu
  have hden_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - (starRingEnd ℂ) b * w ≠ 0 := fun w hw h0 ↦ by
    have hmul : ‖(starRingEnd ℂ) b * w‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg b, norm_nonneg w, mem_ball_zero_iff.mp hw]
    have heq : (starRingEnd ℂ) b * w = 1 := by linear_combination -h0
    rw [heq, norm_one] at hmul
    exact lt_irrefl 1 hmul
  have hψ_0 : ψ 0 = z₀.2 := by simp [ψ, b]
  let h : ℂ → ℂ := fun u ↦ g u * (((1 - ‖u‖ ^ 2) ^ (a / 2) : ℝ) : ℂ)
  have hh_norm : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      ‖h u‖ ^ (2 : ℝ) = ‖g u‖ ^ 2 * (1 - ‖u‖ ^ 2) ^ a := fun u hu ↦ by
    have h1u : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, mem_ball_zero_iff.mp hu]
    dsimp only [h]
    rw [Real.rpow_two, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg h1u.le _), mul_pow,
      ← Real.rpow_natCast ((1 - ‖u‖ ^ 2) ^ (a / 2)) 2, ← Real.rpow_mul h1u.le]
    congr 2; ring
  have hh_int : Integrable (fun u : ℂ ↦ ‖h u‖ ^ (2 : ℝ)) Complex.diskAreaMeasure :=
    hg_int_disk.congr (Complex.ae_mem_ball_diskAreaMeasure.mono fun u hu ↦ (hh_norm u hu).symm)
  have hcomp_int :
      Integrable (fun w : ℂ ↦ ‖h (ψ w)‖ ^ (2 : ℝ) * ‖deriv ψ w‖ ^ 2) Complex.diskAreaMeasure :=
    Complex.integrable_norm_rpow_mul_norm_deriv_sq_of_injOn hψ_diff hψ_maps hψ_bij.injOn hh_int
  have h1b_pos : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have h1mb_pos : 0 < 1 - ‖b‖ := sub_pos.mpr hb_lt
  let K₁ : ℝ := (1 - ‖b‖ ^ 2) / (1 - ‖b‖) ^ 2
  have hK₁_pos : 0 < K₁ := div_pos h1b_pos (sq_pos_of_pos h1mb_pos)
  let K₂ : ℝ := (1 - ‖b‖ ^ 2) / 4
  have hK₂_pos : 0 < K₂ := div_pos h1b_pos (by norm_num)
  have hcomp_lb : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      K₁ ^ a * K₂ ^ 2 * (‖g (ψ w)‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ a) ≤
        ‖h (ψ w)‖ ^ (2 : ℝ) * ‖deriv ψ w‖ ^ 2 := fun w hw ↦ by
    have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]
    have hden_lo : 1 - ‖b‖ ≤ ‖1 - (starRingEnd ℂ) b * w‖ := by
      have h1 : ‖(1 : ℂ)‖ - ‖(starRingEnd ℂ) b * w‖ ≤ ‖1 - (starRingEnd ℂ) b * w‖ :=
        norm_sub_norm_le _ _
      have h2 : ‖(starRingEnd ℂ) b * w‖ ≤ ‖b‖ := by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_of_le_one_right (norm_nonneg b) (mem_ball_zero_iff.mp hw).le
      simp only [norm_one] at h1; linarith
    have hden_hi : ‖1 - (starRingEnd ℂ) b * w‖ ≤ 2 := by
      have h1 : ‖1 - (starRingEnd ℂ) b * w‖ ≤ ‖(1 : ℂ)‖ + ‖(starRingEnd ℂ) b * w‖ :=
        norm_sub_le _ _
      have h2 : ‖(starRingEnd ℂ) b * w‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_conj]
        nlinarith [norm_nonneg b, norm_nonneg w, (mem_ball_zero_iff.mp hw).le]
      simp only [norm_one] at h1; linarith
    have hψ_1sq : 1 - ‖ψ w‖ ^ 2 =
        (1 - ‖b‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - (starRingEnd ℂ) b * w‖ ^ 2 := by
      have hden_sq : 0 < ‖1 - (starRingEnd ℂ) b * w‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (hden_ne w hw))
      dsimp only [ψ]
      rw [norm_div, div_pow, one_sub_div hden_sq.ne']
      congr 1
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_im, Complex.one_im,
        Complex.mul_im]
      ring
    have hψ_le : 1 - ‖ψ w‖ ^ 2 ≤ K₁ * (1 - ‖w‖ ^ 2) := by
      rw [hψ_1sq]
      have hden_sq_ge : (1 - ‖b‖) ^ 2 ≤ ‖1 - (starRingEnd ℂ) b * w‖ ^ 2 :=
        pow_le_pow_left₀ h1mb_pos.le hden_lo 2
      have hdiv_le := div_le_div_of_nonneg_left (mul_nonneg h1b_pos.le h1w_pos.le)
        (sq_pos_of_pos h1mb_pos) hden_sq_ge
      calc (1 - ‖b‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - (starRingEnd ℂ) b * w‖ ^ 2
          ≤ (1 - ‖b‖ ^ 2) * (1 - ‖w‖ ^ 2) / (1 - ‖b‖) ^ 2 := hdiv_le
        _ = K₁ * (1 - ‖w‖ ^ 2) := by dsimp only [K₁]; ring
    have hψ_pow_ge : K₁ ^ a * (1 - ‖w‖ ^ 2) ^ a ≤ (1 - ‖ψ w‖ ^ 2) ^ a := by
      have h1ψ_pos : 0 < 1 - ‖ψ w‖ ^ 2 := by
        nlinarith [norm_nonneg (ψ w), mem_ball_zero_iff.mp (hψ_maps hw)]
      have hpow := Real.rpow_le_rpow_of_nonpos h1ψ_pos hψ_le (by linarith : a ≤ 0)
      rwa [Real.mul_rpow hK₁_pos.le h1w_pos.le] at hpow
    have hderiv_ge : K₂ ≤ ‖deriv ψ w‖ := by
      rw [(TauCeti.hasDerivAt_unitDiscMoebiusFormula b w (hden_ne w hw)).deriv, norm_div, norm_pow]
      have hbb : (starRingEnd ℂ) b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by simp [Complex.conj_mul']
      rw [hbb, show (1 : ℂ) - ((‖b‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg h1b_pos.le]
      exact div_le_div_of_nonneg_left h1b_pos.le
        (sq_pos_of_pos (norm_pos_iff.mpr (hden_ne w hw)))
        (by nlinarith [norm_nonneg (1 - (starRingEnd ℂ) b * w)])
    have hderiv_sq_ge : K₂ ^ 2 ≤ ‖deriv ψ w‖ ^ 2 :=
      pow_le_pow_left₀ hK₂_pos.le hderiv_ge 2
    rw [hh_norm (ψ w) (hψ_maps hw)]
    calc K₁ ^ a * K₂ ^ 2 * (‖g (ψ w)‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ a)
        = (‖g (ψ w)‖ ^ 2 * (K₁ ^ a * (1 - ‖w‖ ^ 2) ^ a)) * K₂ ^ 2 := by ring
      _ ≤ (‖g (ψ w)‖ ^ 2 * (1 - ‖ψ w‖ ^ 2) ^ a) * ‖deriv ψ w‖ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hψ_pow_ge (sq_nonneg _)) hderiv_sq_ge
            (sq_nonneg _) (mul_nonneg (sq_nonneg _)
              (Real.rpow_nonneg (by nlinarith [norm_nonneg (ψ w),
                mem_ball_zero_iff.mp (hψ_maps hw)]) _))
  have hgψ_diff : DifferentiableOn ℂ (g ∘ ψ) (Metric.ball (0 : ℂ) 1) :=
    hg_diff.comp hψ_diff hψ_maps
  have hgψ_int : Integrable (fun w : ℂ ↦ ‖(g ∘ ψ) w‖ ^ 2) (Complex.weightedDiskAreaMeasure a) := by
    rw [Complex.integrable_weightedDiskAreaMeasure_iff]
    let C₀ : ℝ := (K₁ ^ a * K₂ ^ 2)⁻¹
    have hC₀_pos : 0 < C₀ :=
      inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos hK₁_pos a) (sq_pos_of_pos hK₂_pos))
    have haesm : AEStronglyMeasurable (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2) ^ a) • ‖(g ∘ ψ) w‖ ^ 2)
        Complex.diskAreaMeasure := by
      have h1 : AEStronglyMeasurable (g ∘ ψ) Complex.diskAreaMeasure :=
        Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn hgψ_diff.continuousOn
      have h2 : Measurable (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ a) :=
        (continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const a
      exact (h2.aestronglyMeasurable.mul (h1.norm.pow 2)).congr (Eventually.of_forall fun _ ↦ rfl)
    refine (hcomp_int.const_mul C₀).mono haesm ?_
    filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with w hw
    have hlb := hcomp_lb w hw
    have h1w : 0 ≤ (1 - ‖w‖ ^ 2) ^ a :=
      Real.rpow_nonneg (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]) _
    have hle : ((1 - ‖w‖ ^ 2) ^ a) * ‖(g ∘ ψ) w‖ ^ 2 ≤
        C₀ * (‖h (ψ w)‖ ^ (2 : ℝ) * ‖deriv ψ w‖ ^ 2) := by
      calc ((1 - ‖w‖ ^ 2) ^ a) * ‖(g ∘ ψ) w‖ ^ 2
          = C₀ * (K₁ ^ a * K₂ ^ 2 * (‖g (ψ w)‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ a)) := by
              dsimp only [C₀, Function.comp_apply]
              have hne : K₁ ^ a * K₂ ^ 2 ≠ 0 := (inv_pos.mp hC₀_pos).ne'
              field_simp [hne]
        _ ≤ C₀ * (‖h (ψ w)‖ ^ (2 : ℝ) * ‖deriv ψ w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hlb hC₀_pos.le
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg h1w (sq_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg hC₀_pos.le
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)))]
    exact hle
  have hrad_int := Complex.integrableOn_radial_circleAverage_weighted hgψ_int
  have havg_lb : ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖g z₀.2‖ ^ 2 ≤ Real.circleAverage (fun w ↦ ‖(g ∘ ψ) w‖ ^ 2) 0 r := fun r ⟨hr0, hr1⟩ ↦ by
    have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hr1
    have hball_sub : Metric.sphere (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 := by
      rw [abs_of_pos hr0]; exact sphere_subset_closedBall.trans hsub
    have hd_cl : DiffContOnCl ℂ (g ∘ ψ) (Metric.ball (0 : ℂ) |r|) := by
      rw [abs_of_pos hr0]
      exact ⟨hgψ_diff.mono (ball_subset_ball hr1.le),
        hgψ_diff.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
    have hmvp : (g ∘ ψ) 0 = Real.circleAverage (g ∘ ψ) 0 r := hd_cl.circleAverage.symm
    let μ : Measure ℝ := ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))
    have hμ_prob : IsProbabilityMeasure μ := ⟨by
      change (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))) univ = 1
      rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul (inv_pos.mpr Real.two_pi_pos).le,
        inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]⟩
    have hcont : Continuous (fun θ : ℝ ↦ (g ∘ ψ) (circleMap 0 r θ)) :=
      (hgψ_diff.continuousOn.mono hball_sub).comp_continuous (continuous_circleMap 0 r)
        fun θ ↦ circleMap_mem_sphere' 0 r θ
    have hint1 : Integrable (fun θ : ℝ ↦ ‖(g ∘ ψ) (circleMap 0 r θ)‖) μ :=
      ((hcont.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top
    have hint2 : Integrable (fun θ : ℝ ↦ ‖(g ∘ ψ) (circleMap 0 r θ)‖ ^ (2 : ℝ)) μ :=
      (((hcont.norm.rpow_const fun _ ↦ Or.inr zero_le_two).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top
    have hnorm_le : ‖(g ∘ ψ) 0‖ ≤ ∫ θ, ‖(g ∘ ψ) (circleMap 0 r θ)‖ ∂μ := by
      rw [hmvp, Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
      calc (2 * Real.pi)⁻¹ * ‖∫ θ in Ioc 0 (2 * Real.pi), (g ∘ ψ) (circleMap 0 r θ)‖
          ≤ (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), ‖(g ∘ ψ) (circleMap 0 r θ)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
              (inv_nonneg.mpr Real.two_pi_pos.le)
        _ = ∫ θ, ‖(g ∘ ψ) (circleMap 0 r θ)‖ ∂μ := by
            rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr Real.two_pi_pos).le,
              smul_eq_mul]
    have : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩
    have hjensen := Complex.DiskBergmanSpace.rpow_integral_norm_le_integral_norm_rpow (p := 2)
      hint1 hint2
    have hp_eq : ∫ θ, ‖(g ∘ ψ) (circleMap 0 r θ)‖ ^ (2 : ℝ) ∂μ =
        Real.circleAverage (fun z ↦ ‖(g ∘ ψ) z‖ ^ 2) 0 r := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr Real.two_pi_pos).le,
        Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
      simp only [Real.rpow_two, smul_eq_mul]
    rw [hp_eq] at hjensen
    have hsq := (Real.rpow_le_rpow (norm_nonneg _) hnorm_le zero_le_two).trans hjensen
    rw [Real.rpow_two, Function.comp_apply, hψ_0] at hsq
    exact hsq
  let c : ℝ := ‖g z₀.2‖ ^ 2 / 2
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hg_ne)) two_pos
  have hint_half : IntegrableOn (fun r : ℝ ↦ 1 / (1 - r)) (Ioo (1 / 2 : ℝ) 1) volume := by
    have hsub : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 := fun r hr ↦ ⟨by linarith [hr.1], hr.2⟩
    have hrad_half := hrad_int.mono_set hsub
    have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ 1 / (1 - r))
        (volume.restrict (Ioo (1 / 2 : ℝ) 1)) :=
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun r hr ↦ by dsimp; linarith [hr.2]).aestronglyMeasurable measurableSet_Ioo
    refine (hrad_half.const_mul c⁻¹).mono hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hr_half : 1 / 2 ≤ r := hr.1.le
    have h1r_pos : 0 < 1 - r := by linarith [hr.2]
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr0, hr.2]
    have h1r2_le1 : 1 - r ^ 2 ≤ 1 := by nlinarith [hr0]
    have hpow_ge : (2 * (1 - r))⁻¹ ≤ (1 - r ^ 2) ^ a := by
      have h1 : (1 - r ^ 2) ^ (-1 : ℝ) ≤ (1 - r ^ 2) ^ a :=
        Real.rpow_le_rpow_of_exponent_ge h1r2_pos h1r2_le1 ha
      have h2 : (1 - r ^ 2) ^ (-1 : ℝ) = (1 - r ^ 2)⁻¹ := Real.rpow_neg_one _
      have h3 : (2 * (1 - r))⁻¹ ≤ (1 - r ^ 2)⁻¹ :=
        inv_anti₀ h1r2_pos (by nlinarith [hr.2])
      linarith
    have havg := havg_lb r (hsub hr)
    have hmul_le : ‖g z₀.2‖ ^ 2 / 2 * (1 / (1 - r)) ≤
        2 * r * (1 - r ^ 2) ^ a * Real.circleAverage (fun w ↦ ‖(g ∘ ψ) w‖ ^ 2) 0 r := by
      calc ‖g z₀.2‖ ^ 2 / 2 * (1 / (1 - r))
          = 2 * (1 / 2) * (2 * (1 - r))⁻¹ * ‖g z₀.2‖ ^ 2 := by
              field_simp [h1r_pos.ne']
        _ ≤ 2 * r * (1 - r ^ 2) ^ a * Real.circleAverage (fun w ↦ ‖(g ∘ ψ) w‖ ^ 2) 0 r := by
            have h1 : 2 * (1 / 2 : ℝ) * (2 * (1 - r))⁻¹ ≤ 2 * r * (1 - r ^ 2) ^ a :=
              mul_le_mul (by linarith) hpow_ge (by positivity) (by positivity)
            exact mul_le_mul h1 havg (sq_nonneg _) (by positivity)
    have hrhs_nn : 0 ≤ c⁻¹ *
        (2 * r * (1 - r ^ 2) ^ a * Real.circleAverage (fun w ↦ ‖(g ∘ ψ) w‖ ^ 2) 0 r) :=
      mul_nonneg (inv_nonneg.mpr hc_pos.le)
        (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg h1r2_pos.le _))
          (by linarith [sq_nonneg (‖g z₀.2‖)]))
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hrhs_nn]
    calc 1 / (1 - r) = c⁻¹ * (c * (1 / (1 - r))) := by
          dsimp only [c]; field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * (2 * r * (1 - r ^ 2) ^ a * Real.circleAverage (fun w ↦ ‖(g ∘ ψ) w‖ ^ 2) 0 r) :=
          mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hc_pos.le)
  have hfin_half : ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (1 / (1 - r)) < ⊤ := by
    have hlt := hint_half.2
    rw [HasFiniteIntegral] at hlt
    have heq : ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (1 / (1 - r)) =
        ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ‖1 / (1 - r)‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [Real.eNorm_of_nonneg (div_nonneg zero_le_one (sub_pos.mpr hr.2).le)]
    rwa [heq]
  have htop := lintegral_one_sub_inv_eq_top (η := 1 / 2) (by norm_num) (by norm_num)
  have heq_top : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [heq_top] at htop
  rw [htop] at hfin_half
  exact lt_irrefl ⊤ hfin_half

/-! ### Main Boundedness Theorem (Theorem 2.5) -/

/-- Generalization of Theorem 2.5 from unique to finite nonempty $\mathbb{T}^2$
zero sets: if `p₁, p₂` are stable on `Complex.bidisc` and each has a nonempty finite zero locus on
`Complex.distinguishedBoundary`, then there exists `q > 0` such that
`C_Φ : A^2_{β/(2q) - 2}(𝔻²) → A^2_β(𝔻²)` is bounded for all `β > 2 * q`, where
`Φ = rifPair p₁ p₂`. -/
theorem theorem_bounded_of_finite_torusZeros {p₁ p₂ : MvPolynomial (Fin 2) ℂ}
    (hp₁ : IsStableOnBidisc p₁) (hp₂ : IsStableOnBidisc p₂)
    (hτ₁ : ∃ τ ∈ Complex.distinguishedBoundary, evalPair p₁ τ = 0)
    (hτ₂ : ∃ τ ∈ Complex.distinguishedBoundary, evalPair p₂ τ = 0)
    (hfin₁ : {τ ∈ Complex.distinguishedBoundary | evalPair p₁ τ = 0}.Finite)
    (hfin₂ : {τ ∈ Complex.distinguishedBoundary | evalPair p₂ τ = 0}.Finite) :
    ∃ q : ℝ, 0 < q ∧
      ∀ β : ℝ, 2 * q < β → Complex.IsBoundedBidiscCompOp (β / (2 * q) - 2) β (rifPair p₁ p₂) := by
  have hmaps₁ : MapsTo (rifFun p₁) Complex.bidisc (Metric.ball (0 : ℂ) 1) :=
    mapsTo_rifFun_ball_of_finite_torusZeros hp₁ hτ₁ hfin₁
  have hmaps₂ : MapsTo (rifFun p₂) Complex.bidisc (Metric.ball (0 : ℂ) 1) :=
    mapsTo_rifFun_ball_of_finite_torusZeros hp₂ hτ₂ hfin₂
  have hΦ_diff : DifferentiableOn ℂ (rifPair p₁ p₂) Complex.bidisc := by
    have heq : rifPair p₁ p₂ = fun z ↦ (rifFun p₁ z, rifFun p₂ z) := funext (rifPair_def p₁ p₂)
    rw [heq]
    exact (differentiableOn_rifFun hp₁).prodMk (differentiableOn_rifFun hp₂)
  have hΦ_maps : MapsTo (rifPair p₁ p₂) Complex.bidisc Complex.bidisc := by
    intro z hz
    rw [Complex.bidisc_def, rifPair_def]
    exact ⟨hmaps₁ hz, hmaps₂ hz⟩
  obtain ⟨q₁, hq₁, c₁, hc₁, hlow₁⟩ := exists_uniform_rifFun_sub_torus_lower hp₁ hmaps₁
  obtain ⟨q₂, hq₂, c₂, hc₂, hlow₂⟩ := exists_uniform_rifFun_sub_torus_lower hp₂ hmaps₂
  refine ⟨max q₁ q₂, lt_of_lt_of_le hq₁ (le_max_left q₁ q₂), fun β hβ ↦ ?_⟩
  set q : ℝ := max q₁ q₂
  have hq_pos : 0 < q := lt_of_lt_of_le hq₁ (le_max_left q₁ q₂)
  have hβ_pos : 0 < β := by linarith
  have ha_gt : -1 < β / (2 * q) - 2 := by
    have h1 : 1 < β / (2 * q) := (one_lt_div (by positivity)).mpr hβ
    linarith
  have : Fact (-1 < β / (2 * q) - 2) := ⟨ha_gt⟩
  rw [Complex.bidiscCompOp_bounded_iff_carleson (β / (2 * q) - 2) β hΦ_diff hΦ_maps]
  obtain ⟨C₀, hC₀, hvol⟩ :=
    weightedBidiscMeasure_preimage_le_of_two_bounds β q₁ q₂ hβ_pos hq₁ hq₂ c₁⁻¹ c₂⁻¹
      (inv_pos.mpr hc₁) (inv_pos.mpr hc₂)
  obtain ⟨ca₁, _, hca₁, _, hbox⟩ :=
    Complex.weightedBidiscMeasure_bidiscCarlesonBox_bounds (β / (2 * q) - 2)
  refine ⟨C₀ / ca₁, div_pos hC₀ hca₁, fun ζ hζ δ hδ₁ hδ₂ ↦ ?_⟩
  have hζ_norm : ‖ζ.1‖ = 1 ∧ ‖ζ.2‖ = 1 := Complex.mem_distinguishedBoundary_iff.mp hζ
  let S : Set (ℂ × ℂ) := rifPair p₁ p₂ ⁻¹' Complex.bidiscCarlesonBox ζ δ
  have hS_meas : S ∩ Complex.bidisc ⊆
      boundaryProdSublevel ((c₁⁻¹ * δ.1) ^ (1 / q₁)) := by
    refine Subset.trans ?_
      (rifFun_torus_sublevel_subset_boundaryProdSublevel hq₁ hc₁ hlow₁ hζ_norm.1 δ.1)
    intro z ⟨hzS, hzB⟩
    have hbox_mem : rifPair p₁ p₂ z ∈ Complex.bidiscCarlesonBox ζ δ := hzS
    rw [Complex.mem_bidiscCarlesonBox_iff, rifPair_fst] at hbox_mem
    exact ⟨hzB, hbox_mem.1.2⟩
  have hS_meas₂ : S ∩ Complex.bidisc ⊆
      boundaryProdSublevel ((c₂⁻¹ * δ.2) ^ (1 / q₂)) := by
    refine Subset.trans ?_
      (rifFun_torus_sublevel_subset_boundaryProdSublevel hq₂ hc₂ hlow₂ hζ_norm.2 δ.2)
    intro z ⟨hzS, hzB⟩
    have hbox_mem : rifPair p₁ p₂ z ∈ Complex.bidiscCarlesonBox ζ δ := hzS
    rw [Complex.mem_bidiscCarlesonBox_iff, rifPair_snd] at hbox_mem
    exact ⟨hzB, hbox_mem.2.2⟩
  have hV_eq : Complex.weightedBidiscMeasure β S =
      Complex.weightedBidiscMeasure β (S ∩ Complex.bidisc) :=
    weightedBidiscMeasure_inter_bidisc β S
  have hV_le := hvol (S ∩ Complex.bidisc) δ.1 δ.2 hδ₁ hδ₂ hS_meas hS_meas₂
  have hbox_lo := (hbox ζ hζ δ hδ₁ hδ₂).1
  have hexp : β / (2 * q) - 2 + 2 = β / (2 * q) := by ring
  rw [hexp] at hbox_lo
  rw [hV_eq]
  refine hV_le.trans ?_
  calc ENNReal.ofReal (C₀ * (δ.1 ^ (β / (2 * q)) * δ.2 ^ (β / (2 * q))))
      = ENNReal.ofReal (C₀ / ca₁) *
          ENNReal.ofReal (ca₁ * (δ.1 ^ (β / (2 * q)) * δ.2 ^ (β / (2 * q)))) := by
        rw [← ENNReal.ofReal_mul (div_pos hC₀ hca₁).le]
        congr 1
        field_simp [hca₁.ne']
    _ ≤ ENNReal.ofReal (C₀ / ca₁) *
          Complex.weightedBidiscMeasure (β / (2 * q) - 2) (Complex.bidiscCarlesonBox ζ δ) :=
        mul_le_mul_of_nonneg_left hbox_lo zero_le

/-- **Theorem 2.5** (`main.tex` lines 72–100): let $\Phi = (\phi, \psi)$ with
$\phi = \widetilde{p}_1/p_1$ and $\psi = \widetilde{p}_2/p_2$, where
$p_1, p_2 \in \mathbb{C}[z_1, z_2]$ are stable on $\mathbb{D}^2$ and each has a unique zero on
$\mathbb{T}^2$. Then there exists $q > 0$ such that
$C_\Phi : A^2_{\beta/(2q) - 2}(\mathbb{D}^2) \to A^2_\beta(\mathbb{D}^2)$ is bounded for all
$\beta > 2q$. -/
theorem theorem_bounded {p₁ p₂ : MvPolynomial (Fin 2) ℂ}
    (hp₁ : IsStableOnBidisc p₁) (hp₂ : IsStableOnBidisc p₂)
    (huniq₁ : ∃! τ : ℂ × ℂ, τ ∈ Complex.distinguishedBoundary ∧ evalPair p₁ τ = 0)
    (huniq₂ : ∃! τ : ℂ × ℂ, τ ∈ Complex.distinguishedBoundary ∧ evalPair p₂ τ = 0) :
    ∃ q : ℝ, 0 < q ∧
      ∀ β : ℝ, 2 * q < β → Complex.IsBoundedBidiscCompOp (β / (2 * q) - 2) β (rifPair p₁ p₂) := by
  obtain ⟨τ₁, ⟨hτ₁_bd, hτ₁_z⟩, hτ₁_eq⟩ := huniq₁
  obtain ⟨τ₂, ⟨hτ₂_bd, hτ₂_z⟩, hτ₂_eq⟩ := huniq₂
  have hfin₁ : {τ ∈ Complex.distinguishedBoundary | evalPair p₁ τ = 0}.Finite :=
    (Set.finite_singleton τ₁).subset fun τ hτ ↦ hτ₁_eq τ ⟨hτ.1, hτ.2⟩
  have hfin₂ : {τ ∈ Complex.distinguishedBoundary | evalPair p₂ τ = 0}.Finite :=
    (Set.finite_singleton τ₂).subset fun τ hτ ↦ hτ₂_eq τ ⟨hτ.1, hτ.2⟩
  exact theorem_bounded_of_finite_torusZeros hp₁ hp₂ ⟨τ₁, hτ₁_bd, hτ₁_z⟩ ⟨τ₂, hτ₂_bd, hτ₂_z⟩
    hfin₁ hfin₂

/-! ### Explicit Exponent $q = 2$ for Knese and Twisted-Knese Symbols (Section 3) -/

/-- Explicit sum-of-squares Łojasiewicz bound with $q = 2$ for the Knese function $\varphi$:
for every unimodular $\zeta \in \mathbb{T}$ and $z \in \mathbb{D}^2$,
`(1 / 64) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ 2 ≤ ‖kneseRif z - ζ‖`. -/
theorem kneseRif_sub_torus_lower {ζ : ℂ} (hζ : ‖ζ‖ = 1) {z : ℂ × ℂ} (hz : z ∈ Complex.bidisc) :
    (1 / 64 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ 2 ≤ ‖kneseRif z - ζ‖ := by
  have hz_pair := Complex.mem_bidisc_iff.mp hz
  have h1_nn : 0 ≤ 1 - ‖z.1‖ ^ 2 := by nlinarith [norm_nonneg z.1, hz_pair.1]
  have h2_nn : 0 ≤ 1 - ‖z.2‖ ^ 2 := by nlinarith [norm_nonneg z.2, hz_pair.2]
  have hp_ne : evalPair knesePoly z ≠ 0 :=
    (isStableOnBidisc_def knesePoly).mp isStableOnBidisc_knesePoly z hz
  have hp_pos : 0 < ‖evalPair knesePoly z‖ := norm_pos_iff.mpr hp_ne
  have hp_le : ‖evalPair knesePoly z‖ ≤ 4 := by
    rw [evalPair_knesePoly]
    have htri1 : ‖(2 : ℂ) - z.1‖ ≤ ‖(2 : ℂ)‖ + ‖z.1‖ := norm_sub_le _ _
    have htri2 : ‖(2 : ℂ) - z.1 - z.2‖ ≤ ‖(2 : ℂ) - z.1‖ + ‖z.2‖ := norm_sub_le _ _
    have h2 : ‖(2 : ℂ)‖ = 2 := Complex.norm_ofNat 2
    linarith [hz_pair.1, hz_pair.2]
  have hmaps : MapsTo (rifFun knesePoly) Complex.bidisc (Metric.ball (0 : ℂ) 1) :=
    mapsTo_rifFun_ball_of_unique_torusZero isStableOnBidisc_knesePoly unique_torusZero_knesePoly
  have hphi_lt : ‖kneseRif z‖ < 1 := by
    rw [kneseRif_def]
    exact mem_ball_zero_iff.mp (hmaps hz)
  have hrefl_eq : evalPair (reflectPoly knesePoly) z = 2 * z.1 * z.2 - z.1 - z.2 := by
    rw [reflectPoly_knesePoly]
    simp [sub_eq_add_neg]
  have hsum_pos : 0 < ‖evalPair knesePoly z‖ + ‖evalPair (reflectPoly knesePoly) z‖ :=
    add_pos_of_pos_of_nonneg hp_pos (norm_nonneg _)
  have hsum_le : ‖evalPair knesePoly z‖ *
      (‖evalPair knesePoly z‖ + ‖evalPair (reflectPoly knesePoly) z‖) ≤ 32 := by
    have hrefl_le : ‖evalPair (reflectPoly knesePoly) z‖ ≤ 4 := by
      have := norm_reflectPoly_le_of_isStableOnBidisc isStableOnBidisc_knesePoly hz
      linarith
    calc ‖evalPair knesePoly z‖ *
          (‖evalPair knesePoly z‖ + ‖evalPair (reflectPoly knesePoly) z‖)
        ≤ 4 * (4 + 4) := mul_le_mul hp_le (by linarith) hsum_pos.le (by norm_num)
      _ = 32 := by norm_num
  have hSos : (1 / 2 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ 2 ≤
      ‖evalPair knesePoly z‖ ^ 2 - ‖evalPair (reflectPoly knesePoly) z‖ ^ 2 := by
    rw [evalPair_knesePoly, hrefl_eq, knese_sum_of_squares]
    have h1_le_z1 : 1 - ‖z.1‖ ^ 2 ≤ 2 * ‖1 - z.1‖ := by
      have htri : 1 - ‖z.1‖ ≤ ‖1 - z.1‖ := by
        simpa [norm_one] using norm_sub_norm_le (1 : ℂ) z.1
      have hsq : 1 - ‖z.1‖ ^ 2 ≤ 2 * (1 - ‖z.1‖) := by nlinarith [norm_nonneg z.1, hz_pair.1]
      linarith
    have h1_le_z2 : 1 - ‖z.2‖ ^ 2 ≤ 2 * ‖1 - z.2‖ := by
      have htri : 1 - ‖z.2‖ ≤ ‖1 - z.2‖ := by
        simpa [norm_one] using norm_sub_norm_le (1 : ℂ) z.2
      have hsq : 1 - ‖z.2‖ ^ 2 ≤ 2 * (1 - ‖z.2‖) := by nlinarith [norm_nonneg z.2, hz_pair.2]
      linarith
    have hsq1 : (1 - ‖z.1‖ ^ 2) ^ 2 ≤ 4 * ‖1 - z.1‖ ^ 2 := by
      nlinarith [norm_nonneg (1 - z.1)]
    have hsq2 : (1 - ‖z.2‖ ^ 2) ^ 2 ≤ 4 * ‖1 - z.2‖ ^ 2 := by
      nlinarith [norm_nonneg (1 - z.2)]
    have h1_le1 : 1 - ‖z.1‖ ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg _)
    have h2_le1 : 1 - ‖z.2‖ ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg _)
    have hterm1 : (1 - ‖z.1‖ ^ 2) ^ 2 * (1 - ‖z.2‖ ^ 2) ^ 2 ≤
        (1 - ‖z.2‖ ^ 2) * (4 * ‖1 - z.1‖ ^ 2) := by
      calc (1 - ‖z.1‖ ^ 2) ^ 2 * (1 - ‖z.2‖ ^ 2) ^ 2
          ≤ (4 * ‖1 - z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
        _ ≤ (4 * ‖1 - z.1‖ ^ 2) * ((1 - ‖z.2‖ ^ 2) * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith
        _ = (1 - ‖z.2‖ ^ 2) * (4 * ‖1 - z.1‖ ^ 2) := by ring
    have hterm2 : (1 - ‖z.1‖ ^ 2) ^ 2 * (1 - ‖z.2‖ ^ 2) ^ 2 ≤
        (1 - ‖z.1‖ ^ 2) * (4 * ‖1 - z.2‖ ^ 2) := by
      calc (1 - ‖z.1‖ ^ 2) ^ 2 * (1 - ‖z.2‖ ^ 2) ^ 2
          ≤ (1 - ‖z.1‖ ^ 2) ^ 2 * (4 * ‖1 - z.2‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
        _ ≤ ((1 - ‖z.1‖ ^ 2) * 1) * (4 * ‖1 - z.2‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith
        _ = (1 - ‖z.1‖ ^ 2) * (4 * ‖1 - z.2‖ ^ 2) := by ring
    nlinarith
  have hdiff_id :
      (‖evalPair knesePoly z‖ ^ 2 - ‖evalPair (reflectPoly knesePoly) z‖ ^ 2) /
          (‖evalPair knesePoly z‖ *
            (‖evalPair knesePoly z‖ + ‖evalPair (reflectPoly knesePoly) z‖)) =
        1 - ‖kneseRif z‖ := by
    rw [kneseRif_def, rifFun_def, norm_div]
    field_simp [hp_pos.ne', hsum_pos.ne']
    ring
  have htri : 1 - ‖kneseRif z‖ ≤ ‖kneseRif z - ζ‖ := by
    calc 1 - ‖kneseRif z‖ = ‖ζ‖ - ‖kneseRif z‖ := by rw [hζ]
      _ ≤ ‖ζ - kneseRif z‖ := norm_sub_norm_le ζ (kneseRif z)
      _ = ‖kneseRif z - ζ‖ := norm_sub_rev ζ (kneseRif z)
  have hdiff_nn : 0 ≤ ‖evalPair knesePoly z‖ ^ 2 - ‖evalPair (reflectPoly knesePoly) z‖ ^ 2 :=
    (by positivity : 0 ≤ (1 / 2 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ 2).trans hSos
  calc (1 / 64 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ 2
      = ((1 / 2 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ 2) / 32 := by ring
    _ ≤ (‖evalPair knesePoly z‖ ^ 2 - ‖evalPair (reflectPoly knesePoly) z‖ ^ 2) / 32 :=
        div_le_div_of_nonneg_right hSos (by norm_num)
    _ ≤ (‖evalPair knesePoly z‖ ^ 2 - ‖evalPair (reflectPoly knesePoly) z‖ ^ 2) /
          (‖evalPair knesePoly z‖ *
            (‖evalPair knesePoly z‖ + ‖evalPair (reflectPoly knesePoly) z‖)) :=
        div_le_div_of_nonneg_left hdiff_nn (mul_pos hp_pos hsum_pos) hsum_le
    _ = 1 - ‖kneseRif z‖ := hdiff_id
    _ ≤ ‖kneseRif z - ζ‖ := htri

/-- Explicit sum-of-squares Łojasiewicz bound with $q = 2$ for every twisted-Knese rational inner
function `rifFun (twistedKnesePoly A B)` ($‖A‖ = ‖B‖ = 1$), deduced from `kneseRif_sub_torus_lower`
by the torus rotation $z \mapsto (A z_1, B z_2)$. -/
theorem twistedKneseRif_sub_torus_lower {A B : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {z : ℂ × ℂ} (hz : z ∈ Complex.bidisc) :
    (1 / 64 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ 2 ≤
      ‖rifFun (twistedKnesePoly A B) z - ζ‖ := by
  let w : ℂ × ℂ := (A * z.1, B * z.2)
  have hw_bidisc : w ∈ Complex.bidisc := by
    rw [Complex.mem_bidisc_iff] at hz ⊢
    simpa [w, hA, hB] using hz
  have hA_mul : (starRingEnd ℂ) A * A = 1 := by
    rw [mul_comm, Complex.mul_conj', hA]; norm_num
  have hB_mul : (starRingEnd ℂ) B * B = 1 := by
    rw [mul_comm, Complex.mul_conj', hB]; norm_num
  have hAB_norm : ‖(starRingEnd ℂ) A * (starRingEnd ℂ) B‖ = 1 := by
    simp [hA, hB]
  have hζ'_norm : ‖ζ * (A * B)‖ = 1 := by
    simp [hζ, hA, hB]
  have hp_eq : evalPair (twistedKnesePoly A B) z = evalPair knesePoly w := by
    simp [w]
  have hrefl_eq :
      evalPair (reflectPoly (twistedKnesePoly A B)) z =
        ((starRingEnd ℂ) A * (starRingEnd ℂ) B) * evalPair (reflectPoly knesePoly) w := by
    rw [reflectPoly_twistedKnesePoly hA hB, reflectPoly_knesePoly]
    simp only [evalPair_sub, evalPair_mul, evalPair_ofNat, evalPair_C, evalPair_X_zero,
      evalPair_X_one, w]
    calc 2 * z.1 * z.2 - (starRingEnd ℂ) B * z.1 - (starRingEnd ℂ) A * z.2
        = 2 * ((starRingEnd ℂ) A * A) * ((starRingEnd ℂ) B * B) * z.1 * z.2 -
            (starRingEnd ℂ) B * ((starRingEnd ℂ) A * A) * z.1 -
            (starRingEnd ℂ) A * ((starRingEnd ℂ) B * B) * z.2 := by
            rw [hA_mul, hB_mul]; ring
      _ = ((starRingEnd ℂ) A * (starRingEnd ℂ) B) *
            (2 * (A * z.1) * (B * z.2) - A * z.1 - B * z.2) := by
            ring
  have hrif_eq :
      ‖rifFun (twistedKnesePoly A B) z - ζ‖ = ‖kneseRif w - ζ * (A * B)‖ := by
    have hinv_AB : ((starRingEnd ℂ) A * (starRingEnd ℂ) B) * (A * B) = 1 := by
      calc ((starRingEnd ℂ) A * (starRingEnd ℂ) B) * (A * B)
          = ((starRingEnd ℂ) A * A) * ((starRingEnd ℂ) B * B) := by ring
        _ = 1 := by rw [hA_mul, hB_mul, one_mul]
    rw [rifFun_def, hrefl_eq, hp_eq, kneseRif_def, rifFun_def]
    calc ‖((starRingEnd ℂ) A * (starRingEnd ℂ) B) * evalPair (reflectPoly knesePoly) w /
            evalPair knesePoly w - ζ‖
        = ‖((starRingEnd ℂ) A * (starRingEnd ℂ) B) *
            (evalPair (reflectPoly knesePoly) w / evalPair knesePoly w - ζ * (A * B))‖ := by
            congr 1
            rw [mul_sub, mul_div_assoc', mul_comm ζ (A * B), ← mul_assoc, hinv_AB, one_mul]
      _ = ‖(starRingEnd ℂ) A * (starRingEnd ℂ) B‖ *
            ‖evalPair (reflectPoly knesePoly) w / evalPair knesePoly w - ζ * (A * B)‖ :=
            norm_mul _ _
      _ = ‖evalPair (reflectPoly knesePoly) w / evalPair knesePoly w - ζ * (A * B)‖ := by
            rw [hAB_norm, one_mul]
  have hlow := kneseRif_sub_torus_lower hζ'_norm hw_bidisc
  have hprod_eq : (1 - ‖w.1‖ ^ 2) * (1 - ‖w.2‖ ^ 2) = (1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2) := by
    simp [w, hA, hB]
  simpa only [hrif_eq, hprod_eq] using hlow

/-- **Section 3 Knese Diagonal Boundedness** (`main.tex` lines 103–104): for the Knese diagonal
symbol $\Phi = (\varphi, \varphi) = \mathrm{rifPair}(p_{\mathrm{Knese}}, p_{\mathrm{Knese}})$,
the composition operator $C_\Phi : A^2_{\beta/4 - 2}(\mathbb{D}^2) \to A^2_\beta(\mathbb{D}^2)$
is bounded for all $\beta > 4$ (corresponding to $q = 2$ in Theorem 2.5). -/
theorem theorem_knese_diagonal_bounded {β : ℝ} (hβ : 4 < β) :
    Complex.IsBoundedBidiscCompOp (β / 4 - 2) β (rifPair knesePoly knesePoly) := by
  have ha_gt : -1 < β / 4 - 2 := by linarith
  have : Fact (-1 < β / 4 - 2) := ⟨ha_gt⟩
  have hmaps : MapsTo (rifFun knesePoly) Complex.bidisc (Metric.ball (0 : ℂ) 1) :=
    mapsTo_rifFun_ball_of_unique_torusZero isStableOnBidisc_knesePoly unique_torusZero_knesePoly
  have hΦ_diff : DifferentiableOn ℂ (rifPair knesePoly knesePoly) Complex.bidisc := by
    have heq : rifPair knesePoly knesePoly = fun z ↦ (rifFun knesePoly z, rifFun knesePoly z) :=
      funext (rifPair_def knesePoly knesePoly)
    rw [heq]
    exact (differentiableOn_rifFun isStableOnBidisc_knesePoly).prodMk
      (differentiableOn_rifFun isStableOnBidisc_knesePoly)
  have hΦ_maps : MapsTo (rifPair knesePoly knesePoly) Complex.bidisc Complex.bidisc := by
    intro z hz
    rw [Complex.bidisc_def, rifPair_def]
    exact ⟨hmaps hz, hmaps hz⟩
  rw [Complex.bidiscCompOp_bounded_iff_carleson (β / 4 - 2) β hΦ_diff hΦ_maps]
  obtain ⟨C₀, hC₀, hvol⟩ :=
    weightedBidiscMeasure_preimage_le_of_two_bounds β 2 2 (by linarith) two_pos two_pos 64 64
      (by norm_num) (by norm_num)
  obtain ⟨ca₁, _, hca₁, _, hbox⟩ :=
    Complex.weightedBidiscMeasure_bidiscCarlesonBox_bounds (β / 4 - 2)
  refine ⟨C₀ / ca₁, div_pos hC₀ hca₁, fun ζ hζ δ hδ₁ hδ₂ ↦ ?_⟩
  have hζ_norm := Complex.mem_distinguishedBoundary_iff.mp hζ
  let S : Set (ℂ × ℂ) := rifPair knesePoly knesePoly ⁻¹' Complex.bidiscCarlesonBox ζ δ
  have hlow : ∀ z ∈ Complex.bidisc,
      (1 / 64 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ (2 : ℝ) ≤ ‖rifFun knesePoly z - ζ.1‖ :=
    fun z hz ↦ by
      simpa only [kneseRif_def, Real.rpow_two] using kneseRif_sub_torus_lower hζ_norm.1 hz
  have hlow₂ : ∀ z ∈ Complex.bidisc,
      (1 / 64 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ (2 : ℝ) ≤ ‖rifFun knesePoly z - ζ.2‖ :=
    fun z hz ↦ by
      simpa only [kneseRif_def, Real.rpow_two] using kneseRif_sub_torus_lower hζ_norm.2 hz
  have hS₁ : S ∩ Complex.bidisc ⊆ boundaryProdSublevel ((64 * δ.1) ^ (1 / (2 : ℝ))) := by
    have hsub := rifFun_sublevel_subset_boundaryProdSublevel (p := knesePoly) (ζ := ζ.1)
      (q := 2) (c := 1 / 64) two_pos (by norm_num) δ.1 hlow
    have hinv64 : (1 / 64 : ℝ)⁻¹ * δ.1 = 64 * δ.1 := by norm_num
    rw [hinv64] at hsub
    intro z ⟨hzS, hzB⟩
    have hbox_mem : rifPair knesePoly knesePoly z ∈ Complex.bidiscCarlesonBox ζ δ := hzS
    rw [Complex.mem_bidiscCarlesonBox_iff, rifPair_fst] at hbox_mem
    exact hsub ⟨hzB, hbox_mem.1.2⟩
  have hS₂ : S ∩ Complex.bidisc ⊆ boundaryProdSublevel ((64 * δ.2) ^ (1 / (2 : ℝ))) := by
    have hsub := rifFun_sublevel_subset_boundaryProdSublevel (p := knesePoly) (ζ := ζ.2)
      (q := 2) (c := 1 / 64) two_pos (by norm_num) δ.2 hlow₂
    have hinv64 : (1 / 64 : ℝ)⁻¹ * δ.2 = 64 * δ.2 := by norm_num
    rw [hinv64] at hsub
    intro z ⟨hzS, hzB⟩
    have hbox_mem : rifPair knesePoly knesePoly z ∈ Complex.bidiscCarlesonBox ζ δ := hzS
    rw [Complex.mem_bidiscCarlesonBox_iff, rifPair_snd] at hbox_mem
    exact hsub ⟨hzB, hbox_mem.2.2⟩
  have hV_eq : Complex.weightedBidiscMeasure β S =
      Complex.weightedBidiscMeasure β (S ∩ Complex.bidisc) :=
    weightedBidiscMeasure_inter_bidisc β S
  have hV_le := hvol (S ∩ Complex.bidisc) δ.1 δ.2 hδ₁ hδ₂ hS₁ hS₂
  have hbox_lo := (hbox ζ hζ δ hδ₁ hδ₂).1
  have hmax : max (2 : ℝ) 2 = 2 := max_self 2
  have hexp1 : β / (2 * max (2 : ℝ) 2) = β / 4 := by rw [hmax]; ring
  have hexp2 : β / 4 - 2 + 2 = β / 4 := by ring
  rw [hexp1] at hV_le
  rw [hexp2] at hbox_lo
  rw [hV_eq]
  refine hV_le.trans ?_
  calc ENNReal.ofReal (C₀ * (δ.1 ^ (β / 4) * δ.2 ^ (β / 4)))
      = ENNReal.ofReal (C₀ / ca₁) * ENNReal.ofReal (ca₁ * (δ.1 ^ (β / 4) * δ.2 ^ (β / 4))) := by
        rw [← ENNReal.ofReal_mul (div_pos hC₀ hca₁).le]
        congr 1
        field_simp [hca₁.ne']
    _ ≤ ENNReal.ofReal (C₀ / ca₁) *
          Complex.weightedBidiscMeasure (β / 4 - 2) (Complex.bidiscCarlesonBox ζ δ) :=
        mul_le_mul_of_nonneg_left hbox_lo zero_le

/-- **Section 3 Twisted-Knese Family Boundedness** (`main.tex` lines 104–106): for all unimodular
parameters $A, B \in \mathbb{T}$ (including $A, B \in \mathbb{T} \setminus \{1\}$ with
$|A| + |B| = 2$), the rotated Knese symbol $\Phi_{A, B} = (\varphi, \widetilde{p}_{A,B}/p_{A,B})$
induces a bounded composition operator
$C_{\Phi_{A, B}} : A^2_{\beta/4 - 2}(\mathbb{D}^2) \to A^2_\beta(\mathbb{D}^2)$ for all
$\beta > 4$. -/
theorem theorem_twistedKnesePair_bounded {A B : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    {β : ℝ} (hβ : 4 < β) :
    Complex.IsBoundedBidiscCompOp (β / 4 - 2) β (twistedKnesePair A B) := by
  have ha_gt : -1 < β / 4 - 2 := by linarith
  have : Fact (-1 < β / 4 - 2) := ⟨ha_gt⟩
  have hp_knese := isStableOnBidisc_knesePoly
  have hp_tw := isStableOnBidisc_twistedKnesePoly hA hB
  have hmaps₁ : MapsTo (rifFun knesePoly) Complex.bidisc (Metric.ball (0 : ℂ) 1) :=
    mapsTo_rifFun_ball_of_unique_torusZero hp_knese unique_torusZero_knesePoly
  have hmaps₂ : MapsTo (rifFun (twistedKnesePoly A B)) Complex.bidisc (Metric.ball (0 : ℂ) 1) :=
    mapsTo_rifFun_ball_of_unique_torusZero hp_tw (unique_torusZero_twistedKnesePoly hA hB)
  have hΦ_diff : DifferentiableOn ℂ (twistedKnesePair A B) Complex.bidisc := by
    have heq : twistedKnesePair A B = fun z ↦
        (rifFun knesePoly z, rifFun (twistedKnesePoly A B) z) := by
      funext z
      rw [twistedKnesePair_def, rifPair_def]
    rw [heq]
    exact (differentiableOn_rifFun hp_knese).prodMk (differentiableOn_rifFun hp_tw)
  have hΦ_maps : MapsTo (twistedKnesePair A B) Complex.bidisc Complex.bidisc := by
    intro z hz
    rw [Complex.bidisc_def, twistedKnesePair_def, rifPair_def]
    exact ⟨hmaps₁ hz, hmaps₂ hz⟩
  rw [Complex.bidiscCompOp_bounded_iff_carleson (β / 4 - 2) β hΦ_diff hΦ_maps]
  obtain ⟨C₀, hC₀, hvol⟩ :=
    weightedBidiscMeasure_preimage_le_of_two_bounds β 2 2 (by linarith) two_pos two_pos 64 64
      (by norm_num) (by norm_num)
  obtain ⟨ca₁, _, hca₁, _, hbox⟩ :=
    Complex.weightedBidiscMeasure_bidiscCarlesonBox_bounds (β / 4 - 2)
  refine ⟨C₀ / ca₁, div_pos hC₀ hca₁, fun ζ hζ δ hδ₁ hδ₂ ↦ ?_⟩
  have hζ_norm := Complex.mem_distinguishedBoundary_iff.mp hζ
  let S : Set (ℂ × ℂ) := twistedKnesePair A B ⁻¹' Complex.bidiscCarlesonBox ζ δ
  have hlow₁ : ∀ z ∈ Complex.bidisc,
      (1 / 64 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ (2 : ℝ) ≤ ‖rifFun knesePoly z - ζ.1‖ :=
    fun z hz ↦ by
      simpa only [kneseRif_def, Real.rpow_two] using kneseRif_sub_torus_lower hζ_norm.1 hz
  have hlow₂ : ∀ z ∈ Complex.bidisc,
      (1 / 64 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ (2 : ℝ) ≤
        ‖rifFun (twistedKnesePoly A B) z - ζ.2‖ :=
    fun z hz ↦ by
      simpa only [Real.rpow_two] using twistedKneseRif_sub_torus_lower hA hB hζ_norm.2 hz
  have hS₁ : S ∩ Complex.bidisc ⊆ boundaryProdSublevel ((64 * δ.1) ^ (1 / (2 : ℝ))) := by
    have hsub := rifFun_sublevel_subset_boundaryProdSublevel (p := knesePoly) (ζ := ζ.1)
      (q := 2) (c := 1 / 64) two_pos (by norm_num) δ.1 hlow₁
    have hinv64 : (1 / 64 : ℝ)⁻¹ * δ.1 = 64 * δ.1 := by norm_num
    rw [hinv64] at hsub
    intro z ⟨hzS, hzB⟩
    have hbox_mem : twistedKnesePair A B z ∈ Complex.bidiscCarlesonBox ζ δ := hzS
    rw [Complex.mem_bidiscCarlesonBox_iff, twistedKnesePair_def, rifPair_fst] at hbox_mem
    exact hsub ⟨hzB, hbox_mem.1.2⟩
  have hS₂ : S ∩ Complex.bidisc ⊆ boundaryProdSublevel ((64 * δ.2) ^ (1 / (2 : ℝ))) := by
    have hsub := rifFun_sublevel_subset_boundaryProdSublevel (p := twistedKnesePoly A B) (ζ := ζ.2)
      (q := 2) (c := 1 / 64) two_pos (by norm_num) δ.2 hlow₂
    have hinv64 : (1 / 64 : ℝ)⁻¹ * δ.2 = 64 * δ.2 := by norm_num
    rw [hinv64] at hsub
    intro z ⟨hzS, hzB⟩
    have hbox_mem : twistedKnesePair A B z ∈ Complex.bidiscCarlesonBox ζ δ := hzS
    rw [Complex.mem_bidiscCarlesonBox_iff, twistedKnesePair_def, rifPair_snd] at hbox_mem
    exact hsub ⟨hzB, hbox_mem.2.2⟩
  have hV_eq : Complex.weightedBidiscMeasure β S =
      Complex.weightedBidiscMeasure β (S ∩ Complex.bidisc) :=
    weightedBidiscMeasure_inter_bidisc β S
  have hV_le := hvol (S ∩ Complex.bidisc) δ.1 δ.2 hδ₁ hδ₂ hS₁ hS₂
  have hbox_lo := (hbox ζ hζ δ hδ₁ hδ₂).1
  have hmax : max (2 : ℝ) 2 = 2 := max_self 2
  have hexp1 : β / (2 * max (2 : ℝ) 2) = β / 4 := by rw [hmax]; ring
  have hexp2 : β / 4 - 2 + 2 = β / 4 := by ring
  rw [hexp1] at hV_le
  rw [hexp2] at hbox_lo
  rw [hV_eq]
  refine hV_le.trans ?_
  calc ENNReal.ofReal (C₀ * (δ.1 ^ (β / 4) * δ.2 ^ (β / 4)))
      = ENNReal.ofReal (C₀ / ca₁) * ENNReal.ofReal (ca₁ * (δ.1 ^ (β / 4) * δ.2 ^ (β / 4))) := by
        rw [← ENNReal.ofReal_mul (div_pos hC₀ hca₁).le]
        congr 1
        field_simp [hca₁.ne']
    _ ≤ ENNReal.ofReal (C₀ / ca₁) *
          Complex.weightedBidiscMeasure (β / 4 - 2) (Complex.bidiscCarlesonBox ζ δ) :=
        mul_le_mul_of_nonneg_left hbox_lo zero_le

/-! ### Joint Non-Vacuity Instantiation -/

/-- Joint non-vacuity witness verifying that all hypotheses of `theorem_bounded` hold
simultaneously on a genuine non-constant, non-diagonal rational inner symbol pair
`(knesePoly, twistedKnesePoly (-1) (-1))` with distinct boundary singularities `(1, 1)` and
`(-1, -1)`, together with concrete boundedness at `β = 6` (`A²_{-1/2}(𝔻²) → A²_6(𝔻²)`). -/
theorem joint_nonvacuity_example :
    ∃ p₁ p₂ : MvPolynomial (Fin 2) ℂ,
      IsStableOnBidisc p₁ ∧
      IsStableOnBidisc p₂ ∧
      (∃! τ : ℂ × ℂ, τ ∈ Complex.distinguishedBoundary ∧ evalPair p₁ τ = 0) ∧
      (∃! τ : ℂ × ℂ, τ ∈ Complex.distinguishedBoundary ∧ evalPair p₂ τ = 0) ∧
      evalPair p₁ (1, 1) = 0 ∧
      evalPair p₂ (1, 1) ≠ 0 ∧
      Complex.IsBoundedBidiscCompOp ((6 : ℝ) / 4 - 2) 6 (rifPair p₁ p₂) := by
  refine ⟨knesePoly, twistedKnesePoly (-1) (-1), isStableOnBidisc_knesePoly,
    isStableOnBidisc_twistedKnesePoly (by simp) (by simp),
    unique_torusZero_knesePoly, unique_torusZero_twistedKnesePoly (by simp) (by simp),
    by simp; norm_num, by simp; norm_num, ?_⟩
  have htw := theorem_twistedKnesePair_bounded (A := -1) (B := -1) (β := 6) (by simp) (by simp)
    (by norm_num)
  have heq : twistedKnesePair (-1) (-1) = rifPair knesePoly (twistedKnesePoly (-1) (-1)) :=
    funext (twistedKnesePair_def (-1) (-1))
  rwa [← heq]

end Papers.arxiv_2509_04366
