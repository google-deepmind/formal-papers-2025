module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Rubin, Sahil Loomba, Nick S.
   Jones, "Limits of message passing for node classification: How class-bottlenecks restrict
   signal-to-noise ratio", arXiv:2508.17822 (v1), https://arxiv.org/abs/2508.17822. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SparseGeodesic
public import Papers.arxiv_2508_17822.Defs
import Papers.arxiv_2508_17822.PoissonAndEnsembles
import Papers.arxiv_2508_17822.OptimalConnectivity
public import Papers.arxiv_2508_17822.SbmHomophily

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.WalkPatternBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Papers.arxiv_2508_17822.BoundaryLowerBounds
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# SBM Higher-Order Homophily Bounds

This module formalizes `isSparseEnsemble_sbmEdgeProb`, `theorem:sbm_higher_order_homophily`
(`eq:expected_l_homophily_approx`), and explicit counterexample witnesses from Rubin, Loomba, and
Jones, *Limits of message passing for node classification: How class-bottlenecks restrict
signal-to-noise ratio* (`arXiv:2508.17822v1`), proved unconditionally under standard Lean axioms
(the first- and second-order bounds of `lemma:sbm_homophily` live in `SbmFirstOrder` and
`SbmSecondOrder`):

1. **SBM sparse-ensemble verification**:
   - `isSparseEnsemble_sbmEdgeProb`: verifies `IsSparseEnsemble` for SBM sequences
     `sbmEdgeProb (B n) (hB n) (yHat n) (Fintype.card (V n))` with bounded condition numbers,
     positive class proportions/degrees, `B(n)/n ≤ 1`, and `⟨d_n⟩ = o(|V n|)`.
2. **SBM higher-order homophily (`theorem:sbm_higher_order_homophily`,
   `eq:expected_l_homophily_approx`)**:
   - `sbm_higher_order_homophily_bounds`: two-sided `O(⟨d_n⟩⁻¹)` asymptotic bounds for
     `E[higherOrderHomophily (G.moorePenroseSymmAdj) ℓ (y n)]` and
     `E[higherOrderTotalConn (G.moorePenroseSymmAdj) ℓ]` under the repaired `Bhat ^ ℓ`, plus
     `E[higherOrderSelfConn (G.moorePenroseSymmAdj) ℓ] ≤ K_self * (⟨d_n⟩⁻¹ ^ ((ℓ + 1) / 2) +
     |V n|⁻¹)` and the deterministic spectral bound `≤ 1`.
3. **Counterexamples and sharpness**:
   - `eq_expected_l_homophily_approx_two_ell_counterexample`: finite counterexample to the literal
     `Bhat ^ (2 * ℓ)` exponent in `eq:expected_l_homophily_approx`.
   - `completeGraph_selfConn_two`: sharp `⟨d⟩⁻¹` diagonal self-connectivity on complete graphs.

## Source correspondence

`main.tex`:
- `theorem:sbm_higher_order_homophily` (`L1315–1329`, proof `L1945–1994`) and
  `eq:expected_l_homophily_approx` (`L657–662`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for repairs to `eq:expected_l_homophily_approx`
(`Bhat ^ ℓ` instead of `Bhat ^ (2 * ℓ)`) and higher-order diagonal self-connectivity scaling.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators NNReal Topology unitInterval

namespace Papers.arxiv_2508_17822

/-! ### 1. SBM Sparse-Ensemble Verification and Matrix Comparison Helpers -/

section SbmHelpers

/-- Verify `IsSparseEnsemble` for a sequence of SBMs `(V n, yHat n, B n, π n)`. -/
theorem isSparseEnsemble_sbmEdgeProb {V κ : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    {B : ∀ n, Matrix (κ n) (κ n) ℝ} (hB : ∀ n, (B n).IsSymm)
    (π : ∀ n, κ n → ℝ) (yHat : ∀ n, V n → κ n)
    (hcard : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop)
    (hB_nn : ∀ᶠ n in atTop, ∀ u v : κ n, 0 ≤ B n u v)
    (hB_le_n : ∀ᶠ n in atTop, ∀ u v : κ n, B n u v ≤ (Fintype.card (V n) : ℝ))
    (hπ_pos : ∀ᶠ n in atTop, ∀ u : κ n, 0 < π n u)
    (hπ_emp : ∀ᶠ n in atTop, ∀ u : κ n, empClassProp (yHat n) u = π n u)
    (hd_pos : ∀ᶠ n in atTop, 0 < sbmMeanDegree (B n) (π n))
    (hB_deg : ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ u v : κ n,
      B n u v ≤ C * sbmMeanDegree (B n) (π n))
    (hdeg_cmp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ᶠ n in atTop, ∀ u : κ n,
      c₁ * sbmMeanDegree (B n) (π n) ≤ sbmDegreeVec (B n) (π n) u ∧
      sbmDegreeVec (B n) (π n) u ≤ c₂ * sbmMeanDegree (B n) (π n))
    (hmean_o : (fun n ↦ sbmMeanDegree (B n) (π n)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ)) :
    IsSparseEnsemble V (fun n ↦ sbmEdgeProb (B n) (hB n) (yHat n) (Fintype.card (V n))) := by
  rw [isSparseEnsemble_def]
  rcases hB_deg with ⟨C, hC, hB_C⟩
  rcases hdeg_cmp with ⟨c₁, c₂, hc₁, hc₁₂, hc_ev⟩
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  let p : ∀ n, Sym2 (V n) → unitInterval :=
    fun n ↦ sbmEdgeProb (B n) (hB n) (yHat n) (Fintype.card (V n))
  have hcard_pos : ∀ᶠ n in atTop, 0 < Fintype.card (V n) := by
    refine (hcard.eventually_gt_atTop 0).mono fun n hn ↦ ?_
    exact Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hn)
  have hmean_as : (fun n ↦ expectedMeanDegree (p n)) =ᶠ[atTop]
      fun n ↦ sbmMeanDegree (B n) (π n) -
        (Fintype.card (V n) : ℝ)⁻¹ * ∑ u : κ n, π n u * B n u u := by
    filter_upwards [hcard_pos, hB_nn, hB_le_n, hπ_emp] with n hn h0 h1 hπ
    have h0' : ∀ u v, 0 ≤ B n u v / (Fintype.card (V n) : ℝ) := fun u v ↦
      div_nonneg (h0 u v) (Nat.cast_nonneg _)
    have h1' : ∀ u v, B n u v / (Fintype.card (V n) : ℝ) ≤ 1 := fun u v ↦
      (div_le_one (Nat.cast_pos.mpr hn)).mpr (h1 u v)
    exact expectedMeanDegree_sbmEdgeProb (hB n) (π n) (yHat n) rfl hn h0' h1' hπ
  have hdiag_bd : ∀ᶠ n in atTop,
      (Fintype.card (V n) : ℝ)⁻¹ * ∑ u : κ n, π n u * B n u u ≤
        (C / (Fintype.card (V n) : ℝ)) * sbmMeanDegree (B n) (π n) := by
    filter_upwards [hcard_pos, hπ_pos, hπ_emp, hB_C, hB_nn] with n hn hpp hpe hbc hnn
    have hsum1 : ∑ u : κ n, π n u = 1 := by
      have : Nonempty (V n) := Fintype.card_pos_iff.mp hn
      have : ∑ u : κ n, empClassProp (yHat n) u = 1 := sum_empClassProp_eq_one (yHat n)
      simpa [hpe] using this
    have hsum_le : ∑ u : κ n, π n u * B n u u ≤ C * sbmMeanDegree (B n) (π n) := by
      calc
        ∑ u : κ n, π n u * B n u u ≤ ∑ u : κ n, π n u * (C * sbmMeanDegree (B n) (π n)) :=
          Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hbc u u) (hpp u).le
        _ = (∑ u : κ n, π n u) * (C * sbmMeanDegree (B n) (π n)) := (Finset.sum_mul _ _ _).symm
        _ = C * sbmMeanDegree (B n) (π n) := by rw [hsum1, one_mul]
    have hdiv := mul_le_mul_of_nonneg_left hsum_le
      (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (V n))))
    refine hdiv.trans_eq ?_; ring
  have hratio_0 : Tendsto (fun n ↦ C / (Fintype.card (V n) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).div_atTop hcard
  have hev_half : ∀ᶠ n in atTop,
      (1 / 2 : ℝ) * sbmMeanDegree (B n) (π n) ≤ expectedMeanDegree (p n) ∧
      expectedMeanDegree (p n) ≤ sbmMeanDegree (B n) (π n) := by
    have hC_small := hratio_0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hmean_as, hdiag_bd, hC_small, hcard_pos, hπ_pos, hB_nn, hd_pos] with
      n hm hd hCs hn hpp hnn hdp
    have hdiag_nn : 0 ≤ (Fintype.card (V n) : ℝ)⁻¹ * ∑ u : κ n, π n u * B n u u :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun u _ ↦ mul_nonneg (hpp u).le (hnn u u))
    rw [hm]
    refine ⟨?_, by linarith⟩
    have h1 : (Fintype.card (V n) : ℝ)⁻¹ * ∑ u : κ n, π n u * B n u u ≤
        (1 / 2 : ℝ) * sbmMeanDegree (B n) (π n) :=
      hd.trans (mul_le_mul_of_nonneg_right hCs.le hdp.le)
    linarith
  have hdeg_ratio : ∀ᶠ n in atTop, ∀ i : V n,
      (c₁ / 2) * sbmMeanDegree (B n) (π n) ≤ expectedDegreeVec (p n) i := by
    have hC_small := hratio_0.eventually (Iio_mem_nhds (by positivity : 0 < c₁ / 2))
    filter_upwards [hcard_pos, hB_nn, hB_le_n, hπ_emp, hB_C, hc_ev, hd_pos, hC_small] with
      n hn h0 h1 hπ hbc hc hdp hCs i
    have h0' : ∀ u v, 0 ≤ B n u v / (Fintype.card (V n) : ℝ) := fun u v ↦
      div_nonneg (h0 u v) (Nat.cast_nonneg _)
    have h1' : ∀ u v, B n u v / (Fintype.card (V n) : ℝ) ≤ 1 := fun u v ↦
      (div_le_one (Nat.cast_pos.mpr hn)).mpr (h1 u v)
    rw [expectedDegreeVec_sbmEdgeProb_apply (hB n) (π n) (yHat n) rfl h0' h1' hπ i]
    have hc_i := (hc (yHat n i)).1
    have hdiag : B n (yHat n i) (yHat n i) / (Fintype.card (V n) : ℝ) ≤
        (c₁ / 2) * sbmMeanDegree (B n) (π n) := by
      calc
        B n (yHat n i) (yHat n i) / (Fintype.card (V n) : ℝ)
            ≤ (C * sbmMeanDegree (B n) (π n)) / (Fintype.card (V n) : ℝ) :=
              div_le_div_of_nonneg_right (hbc _ _) (Nat.cast_nonneg _)
        _ = (C / (Fintype.card (V n) : ℝ)) * sbmMeanDegree (B n) (π n) := by ring
        _ ≤ (c₁ / 2) * sbmMeanDegree (B n) (π n) :=
              mul_le_mul_of_nonneg_right hCs.le hdp.le
    linarith
  refine ⟨hcard, ?_, ?_, ⟨2 * C, by positivity, ?_⟩, ⟨c₁ / 2, 2 * c₂, by positivity, ?_, ?_⟩, ?_⟩
  · filter_upwards [hev_half, hd_pos] with n hm hdp
    linarith [hm.1]
  · filter_upwards [hdeg_ratio, hd_pos] with n hdr hdp i
    have := hdr i
    have : 0 < c₁ / 2 * sbmMeanDegree (B n) (π n) := mul_pos (by positivity) hdp
    linarith
  · filter_upwards [hcard_pos, hB_nn, hB_le_n, hB_C, hev_half] with n hn h0 h1 hbc hm u v
    by_cases huv : u = v
    · subst huv
      simp only [expectedAdjMatrix_apply, ↓reduceIte]
      exact div_nonneg (mul_nonneg (by positivity) (by linarith [hm.1, hm.2])) (Nat.cast_nonneg _)
    · have h0' : ∀ a b, 0 ≤ B n a b / (Fintype.card (V n) : ℝ) := fun a b ↦
        div_nonneg (h0 a b) (Nat.cast_nonneg _)
      have h1' : ∀ a b, B n a b / (Fintype.card (V n) : ℝ) ≤ 1 := fun a b ↦
        (div_le_one (Nat.cast_pos.mpr hn)).mpr (h1 a b)
      rw [expectedAdjMatrix_sbmEdgeProb_apply_of_ne (hB n) (yHat n) rfl h0' h1' huv,
        sbmBlockExpectedAdj_apply, ← div_eq_inv_mul]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      calc
        B n (yHat n u) (yHat n v) ≤ C * sbmMeanDegree (B n) (π n) := hbc _ _
        _ = 2 * C * ((1 / 2 : ℝ) * sbmMeanDegree (B n) (π n)) := by ring
        _ ≤ 2 * C * expectedMeanDegree (p n) :=
              mul_le_mul_of_nonneg_left hm.1 (by positivity)
  · linarith
  · filter_upwards [hcard_pos, hB_nn, hB_le_n, hπ_emp, hc_ev, hdeg_ratio, hev_half] with
      n hn h0 h1 hπ hc hdr hm i
    have h0' : ∀ a b, 0 ≤ B n a b / (Fintype.card (V n) : ℝ) := fun a b ↦
      div_nonneg (h0 a b) (Nat.cast_nonneg _)
    have h1' : ∀ a b, B n a b / (Fintype.card (V n) : ℝ) ≤ 1 := fun a b ↦
      (div_le_one (Nat.cast_pos.mpr hn)).mpr (h1 a b)
    constructor
    · exact (mul_le_mul_of_nonneg_left hm.2 (by positivity)).trans (hdr i)
    · rw [expectedDegreeVec_sbmEdgeProb_apply (hB n) (π n) (yHat n) rfl h0' h1' hπ i]
      have hdiag0 : 0 ≤ B n (yHat n i) (yHat n i) / (Fintype.card (V n) : ℝ) :=
        h0' (yHat n i) (yHat n i)
      have hc2' := (hc (yHat n i)).2
      have : sbmDegreeVec (B n) (π n) (yHat n i) ≤ 2 * c₂ * expectedMeanDegree (p n) := by
        calc
          sbmDegreeVec (B n) (π n) (yHat n i) ≤ c₂ * sbmMeanDegree (B n) (π n) := hc2'
          _ = 2 * c₂ * ((1 / 2 : ℝ) * sbmMeanDegree (B n) (π n)) := by ring
          _ ≤ 2 * c₂ * expectedMeanDegree (p n) :=
                mul_le_mul_of_nonneg_left hm.1 (by positivity)
      linarith
  · refine Asymptotics.IsBigO.trans_isLittleO ?_ hmean_o
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hev_half, hd_pos] with n hm hdp
    rw [one_mul, Real.norm_of_nonneg (by linarith [hm.1]), Real.norm_of_nonneg hdp.le]
    exact hm.2

private lemma expectedSymmNormAdjMatrix_sbm_pow_le {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] {B : Matrix κ κ ℝ} (hB : B.IsSymm) (hB_nn : ∀ u v, 0 ≤ B u v)
    {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (yHat : V → κ)
    {n : ℕ} (hn : Fintype.card V = n)
    (h1 : ∀ u v, B u v / (n : ℝ) ≤ 1) (hπ : ∀ u, empClassProp yHat u = π u)
    {θ : ℝ} (hθ_nn : 0 ≤ θ)
    (hdeg_lb : ∀ u, sbmDegreeVec B π u ≤ (1 + θ) * (sbmDegreeVec B π u - B u u / (n : ℝ))) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ (i j : V),
      (expectedSymmNormAdjMatrix (sbmEdgeProb B hB yHat n) ^ r) i j ≤
        (1 + θ) ^ r *
          liftBlockMatrix
            (sbmPiInvSqrtMat π * normalizedBlockMatrix B π ^ r * sbmPiInvSqrtMat π) yHat i j := by
  let p := sbmEdgeProb B hB yHat n
  have h0' : ∀ u v, 0 ≤ B u v / (n : ℝ) := fun u v ↦ div_nonneg (hB_nn u v) (Nat.cast_nonneg _)
  have h1' : ∀ u v, B u v / (n : ℝ) ≤ 1 := h1
  let A_blk := liftClassDiag (fun u ↦ (Real.sqrt (sbmDegreeVec B π u))⁻¹) yHat *
      sbmBlockExpectedAdj B yHat *
      liftClassDiag (fun u ↦ (Real.sqrt (sbmDegreeVec B π u))⁻¹) yHat
  have h_nn : ∀ a b : V, 0 ≤ expectedSymmNormAdjMatrix p a b := fun a b ↦ by
    rw [expectedSymmNormAdjMatrix_apply]
    exact mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (expectedAdjMatrix_nonneg p a b))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have h1_le : ∀ a b : V, expectedSymmNormAdjMatrix p a b ≤ (1 + θ) * A_blk a b := fun a b ↦ by
    rw [expectedSymmNormAdjMatrix_apply,
      expectedDegreeVec_sbmEdgeProb_apply hB π yHat hn h0' h1' hπ a,
      expectedDegreeVec_sbmEdgeProb_apply hB π yHat hn h0' h1' hπ b]
    have hA_le : expectedAdjMatrix p a b ≤ sbmBlockExpectedAdj B yHat a b :=
      expectedAdjMatrix_sbmEdgeProb_le_sbmBlockExpectedAdj hB yHat hn h0' h1' a b
    have hd_a_pos : 0 < sbmDegreeVec B π (yHat a) := hd_pos (yHat a)
    have hd_b_pos : 0 < sbmDegreeVec B π (yHat b) := hd_pos (yHat b)
    have hda_sub : 0 < sbmDegreeVec B π (yHat a) - B (yHat a) (yHat a) / (n : ℝ) := by
      have h1a := hdeg_lb (yHat a)
      nlinarith
    have hdb_sub : 0 < sbmDegreeVec B π (yHat b) - B (yHat b) (yHat b) / (n : ℝ) := by
      have h1b := hdeg_lb (yHat b)
      nlinarith
    have hsqrt_a : (Real.sqrt (sbmDegreeVec B π (yHat a) - B (yHat a) (yHat a) / (n : ℝ)))⁻¹ ≤
        Real.sqrt (1 + θ) * (Real.sqrt (sbmDegreeVec B π (yHat a)))⁻¹ := by
      have hle : Real.sqrt (sbmDegreeVec B π (yHat a)) ≤
          Real.sqrt (1 + θ) *
            Real.sqrt (sbmDegreeVec B π (yHat a) - B (yHat a) (yHat a) / (n : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (hdeg_lb (yHat a))
      rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hda_sub)]
      have : Real.sqrt (1 + θ) * (Real.sqrt (sbmDegreeVec B π (yHat a)))⁻¹ *
          Real.sqrt (sbmDegreeVec B π (yHat a) - B (yHat a) (yHat a) / (n : ℝ)) =
          (Real.sqrt (1 + θ) *
            Real.sqrt (sbmDegreeVec B π (yHat a) - B (yHat a) (yHat a) / (n : ℝ))) /
            Real.sqrt (sbmDegreeVec B π (yHat a)) := by ring
      rw [this, one_le_div (Real.sqrt_pos.mpr hd_a_pos)]
      exact hle
    have hsqrt_b : (Real.sqrt (sbmDegreeVec B π (yHat b) - B (yHat b) (yHat b) / (n : ℝ)))⁻¹ ≤
        Real.sqrt (1 + θ) * (Real.sqrt (sbmDegreeVec B π (yHat b)))⁻¹ := by
      have hle : Real.sqrt (sbmDegreeVec B π (yHat b)) ≤
          Real.sqrt (1 + θ) *
            Real.sqrt (sbmDegreeVec B π (yHat b) - B (yHat b) (yHat b) / (n : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (hdeg_lb (yHat b))
      rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hdb_sub)]
      have : Real.sqrt (1 + θ) * (Real.sqrt (sbmDegreeVec B π (yHat b)))⁻¹ *
          Real.sqrt (sbmDegreeVec B π (yHat b) - B (yHat b) (yHat b) / (n : ℝ)) =
          (Real.sqrt (1 + θ) *
            Real.sqrt (sbmDegreeVec B π (yHat b) - B (yHat b) (yHat b) / (n : ℝ))) /
            Real.sqrt (sbmDegreeVec B π (yHat b)) := by ring
      rw [this, one_le_div (Real.sqrt_pos.mpr hd_b_pos)]
      exact hle
    have hAblk_val : A_blk a b =
        (Real.sqrt (sbmDegreeVec B π (yHat a)))⁻¹ * sbmBlockExpectedAdj B yHat a b *
          (Real.sqrt (sbmDegreeVec B π (yHat b)))⁻¹ := by
      have hsbm : sbmBlockExpectedAdj B yHat = liftBlockMatrix B yHat := by
        ext x y; rw [sbmBlockExpectedAdj_apply, liftBlockMatrix_apply]
      have hAblk_lift : A_blk =
          liftBlockMatrix
            (Matrix.diagonal (fun u ↦ (Real.sqrt (sbmDegreeVec B π u))⁻¹) * B *
              Matrix.diagonal (fun u ↦ (Real.sqrt (sbmDegreeVec B π u))⁻¹)) yHat := by
        dsimp [A_blk]
        rw [hsbm, liftClassDiag_mul_liftBlockMatrix, liftBlockMatrix_mul_liftClassDiag]
      rw [hAblk_lift, liftBlockMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        sbmBlockExpectedAdj_apply]
      ring
    rw [hAblk_val]
    calc
      (Real.sqrt (sbmDegreeVec B π (yHat a) - B (yHat a) (yHat a) / (n : ℝ)))⁻¹ *
          expectedAdjMatrix p a b *
          (Real.sqrt (sbmDegreeVec B π (yHat b) - B (yHat b) (yHat b) / (n : ℝ)))⁻¹
          ≤ (Real.sqrt (1 + θ) * (Real.sqrt (sbmDegreeVec B π (yHat a)))⁻¹) *
              sbmBlockExpectedAdj B yHat a b *
              (Real.sqrt (1 + θ) * (Real.sqrt (sbmDegreeVec B π (yHat b)))⁻¹) := by
            refine mul_le_mul (mul_le_mul hsqrt_a hA_le (expectedAdjMatrix_nonneg p a b)
              (by positivity)) hsqrt_b (by positivity) ?_
            exact mul_nonneg (by positivity) (by
              rw [sbmBlockExpectedAdj_apply]
              exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hB_nn _ _))
      _ = (Real.sqrt (1 + θ) * Real.sqrt (1 + θ)) *
            ((Real.sqrt (sbmDegreeVec B π (yHat a)))⁻¹ * sbmBlockExpectedAdj B yHat a b *
              (Real.sqrt (sbmDegreeVec B π (yHat b)))⁻¹) := by ring
      _ = (1 + θ) *
            ((Real.sqrt (sbmDegreeVec B π (yHat a)))⁻¹ * sbmBlockExpectedAdj B yHat a b *
              (Real.sqrt (sbmDegreeVec B π (yHat b)))⁻¹) := by
            rw [Real.mul_self_sqrt (by linarith)]
  intro r hr i j
  have hsm : ((1 + θ) • A_blk) ^ r = (1 + θ) ^ r • A_blk ^ r := by rw [smul_pow]
  have hmat := matrix_pow_le_of_le (M := (1 + θ) • A_blk) h_nn (fun a b ↦ by
    simpa [Matrix.smul_apply, smul_eq_mul] using h1_le a b) r i j
  have hpow_le : (expectedSymmNormAdjMatrix p ^ r) i j ≤ (1 + θ) ^ r * (A_blk ^ r) i j := by
    simpa [hsm, Matrix.smul_apply, smul_eq_mul] using hmat
  have hblk := pow_sbmBlockNormOp_eq_lift B π hπ_pos yHat hπ hr
  have hAblk_eq : A_blk ^ r =
      liftBlockMatrix
        (sbmPiInvSqrtMat π * normalizedBlockMatrix B π ^ r * sbmPiInvSqrtMat π) yHat := hblk
  simpa [p, hAblk_eq] using hpow_le

private lemma rayleigh_quad_le_identity {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM_sym : M.IsSymm) (hM_nn : ∀ u w, 0 ≤ M u w) {v : V → ℝ}
    (hv_pos : ∀ u, 0 < v u) (hMv : ∀ u, (M *ᵥ v) u ≤ v u) (x : V → ℝ)
    {ε : ℝ} (hε : ε ^ 2 = 1) :
    0 ≤ 2 * (x ⬝ᵥ x) + 2 * ε * (x ⬝ᵥ (M *ᵥ x)) := by
  have hpos : 0 ≤ ∑ u : V, ∑ w : V, M u w * (Real.sqrt (v w) / Real.sqrt (v u) * x u +
      ε * (Real.sqrt (v u) / Real.sqrt (v w)) * x w) ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦
      mul_nonneg (hM_nn u w) (sq_nonneg _)
  have hterm : ∀ u w : V, M u w * (Real.sqrt (v w) / Real.sqrt (v u) * x u +
        ε * (Real.sqrt (v u) / Real.sqrt (v w)) * x w) ^ 2 =
      (M u w * v w / v u) * (x u) ^ 2 + (M u w * v u / v w) * (x w) ^ 2 +
        2 * ε * (x u * M u w * x w) := fun u w ↦ by
    field_simp [(Real.sqrt_pos.mpr (hv_pos u)).ne', (Real.sqrt_pos.mpr (hv_pos w)).ne',
      (hv_pos u).ne', (hv_pos w).ne']
    rw [Real.sq_sqrt (hv_pos u).le, Real.sq_sqrt (hv_pos w).le]
    linear_combination (M u w * v w * v u ^ 3 * x w ^ 2) * hε
  simp_rw [hterm, Finset.sum_add_distrib] at hpos
  have hs1 : (∑ u : V, ∑ w : V, (M u w * v w / v u) * (x u) ^ 2) ≤ x ⬝ᵥ x := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have hratio : (∑ w : V, M u w * v w) / v u ≤ 1 :=
      (div_le_one (hv_pos u)).mpr (by simpa [Matrix.mulVec, dotProduct] using hMv u)
    simpa [sq] using mul_le_mul_of_nonneg_right hratio (sq_nonneg (x u))
  have hs2 : (∑ u : V, ∑ w : V, (M u w * v u / v w) * (x w) ^ 2) ≤ x ⬝ᵥ x := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have hrow : (∑ u : V, M u w * v u) ≤ v w := by
      simpa [Matrix.mulVec, dotProduct, hM_sym.apply w] using hMv w
    have hratio : (∑ u : V, M u w * v u) / v w ≤ 1 := (div_le_one (hv_pos w)).mpr hrow
    simpa [sq] using mul_le_mul_of_nonneg_right hratio (sq_nonneg (x w))
  have hs3 : (∑ u : V, ∑ w : V, 2 * ε * (x u * M u w * x w)) = 2 * ε * (x ⬝ᵥ (M *ᵥ x)) := by
    simp_rw [← Finset.mul_sum]; congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
  linarith

private lemma posSemidef_one_sub_pow_moorePenroseSymmAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ℓ : ℕ) : (1 - G.moorePenroseSymmAdj ^ ℓ).PosSemidef := by
  let _ := Classical.decRel G.Adj
  let M := G.moorePenroseSymmAdj
  let hHerm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_moorePenroseSymmAdj
  let v : V → ℝ := fun u ↦ if G.degree u = 0 then 1 else Real.sqrt (G.degree u : ℝ)
  have hv_pos : ∀ u : V, 0 < v u := fun u ↦ by
    dsimp [v]; split_ifs with h0
    · exact zero_lt_one
    · exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))
  have hMv : ∀ u : V, (M *ᵥ v) u ≤ v u := fun u ↦ by
    rw [Matrix.mulVec, dotProduct]
    by_cases hu0 : G.degree u = 0
    · have hadj : ∀ w : V, ¬ G.Adj u w := fun w h ↦ by
        have hpos : 0 < G.degree u := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr h⟩
        omega
      have hsum0 : ∑ w : V, M u w * v w = 0 := Finset.sum_eq_zero fun w _ ↦ by
        simp [M, SimpleGraph.moorePenroseSymmAdj_apply, hadj w]
      rw [hsum0]
      exact (hv_pos u).le
    · have hterm : ∀ w : V, M u w * v w =
          if G.Adj u w then (Real.sqrt (G.degree u : ℝ))⁻¹ else 0 := fun w ↦ by
        rw [show M u w = G.moorePenroseSymmAdj u w from rfl, SimpleGraph.moorePenroseSymmAdj_apply]
        by_cases hadj : G.Adj u w
        · have hw0 : G.degree w ≠ 0 := by
            have hpos : 0 < G.degree w := by
              rw [← G.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset w u).mpr hadj.symm⟩
            omega
          simp only [hadj, ↓reduceIte, v, hw0]
          rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]
          field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0))).ne']
        · simp [hadj]
      simp_rw [hterm]
      have hcard : (∑ w : V, if G.Adj u w then (Real.sqrt (G.degree u : ℝ))⁻¹ else 0) =
          (G.degree u : ℝ) * (Real.sqrt (G.degree u : ℝ))⁻¹ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : Finset.univ.filter (fun w ↦ G.Adj u w) = G.neighborFinset u := by
          ext w; simp [G.mem_neighborFinset]
        rw [hfilt, G.card_neighborFinset_eq_degree]
      rw [hcard]
      have hsqrt_pos : 0 < Real.sqrt (G.degree u : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu0))
      have hsq : (G.degree u : ℝ) * (Real.sqrt (G.degree u : ℝ))⁻¹ =
          Real.sqrt (G.degree u : ℝ) := by
        field_simp [hsqrt_pos.ne']
        exact (Real.sq_sqrt (Nat.cast_nonneg _)).symm
      rw [hsq]
      simp [v, hu0]
  have habs : ∀ x : V → ℝ, |x ⬝ᵥ (M *ᵥ x)| ≤ x ⬝ᵥ x := fun x ↦ abs_le.mpr ⟨by
    linarith [rayleigh_quad_le_identity G.isSymm_moorePenroseSymmAdj G.moorePenroseSymmAdj_nonneg
      hv_pos hMv x (ε := 1) (by norm_num)], by
    linarith [rayleigh_quad_le_identity G.isSymm_moorePenroseSymmAdj G.moorePenroseSymmAdj_nonneg
      hv_pos hMv x (ε := -1) (by norm_num)]⟩
  have heig : ∀ i : V, 0 ≤ 1 - hHerm.eigenvalues i ^ ℓ := fun i ↦ by
    set u : V → ℝ := ⇑(hHerm.eigenvectorBasis i)
    have hu_norm : u ⬝ᵥ u = 1 := by
      have h1 : inner ℝ (hHerm.eigenvectorBasis i) (hHerm.eigenvectorBasis i) = 1 := by simp
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1; simpa [u] using h1
    have hquad : u ⬝ᵥ (M *ᵥ u) = hHerm.eigenvalues i := by
      rw [hHerm.mulVec_eigenvectorBasis i, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
    have h1 := habs u
    rw [hquad, hu_norm] at h1
    have hp : |hHerm.eigenvalues i| ^ ℓ ≤ 1 :=
      (pow_le_pow_left₀ (abs_nonneg _) h1 ℓ).trans_eq (one_pow ℓ)
    linarith [(le_abs_self _).trans ((abs_pow (hHerm.eigenvalues i) ℓ).symm ▸ hp)]
  have hdiag : (Matrix.diagonal fun i ↦ 1 - hHerm.eigenvalues i ^ ℓ).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr heig
  have hsub_diag : (1 : Matrix V V ℝ) - Matrix.diagonal (fun i ↦ hHerm.eigenvalues i ^ ℓ) =
      Matrix.diagonal (fun i ↦ 1 - hHerm.eigenvalues i ^ ℓ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  let e := Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hHerm.eigenvectorUnitary
  have hspec : M ^ ℓ = e (Matrix.diagonal fun i ↦ hHerm.eigenvalues i ^ ℓ) := by
    conv_lhs => rw [hHerm.spectral_theorem]
    rw [← map_pow, Matrix.diagonal_pow]; rfl
  have hconj : 1 - M ^ ℓ = (hHerm.eigenvectorUnitary : Matrix V V ℝ) *
      (Matrix.diagonal fun i ↦ 1 - hHerm.eigenvalues i ^ ℓ) *
      (hHerm.eigenvectorUnitary : Matrix V V ℝ)ᴴ := by
    rw [← map_one e, hspec, ← map_sub, hsub_diag]
    simp only [e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rw [hconj]; exact hdiag.mul_mul_conjTranspose_same (hHerm.eigenvectorUnitary : Matrix V V ℝ)

/-- Every graph satisfies `higherOrderSelfConn G.moorePenroseSymmAdj ℓ ≤ 1`. -/
theorem selfConn_le_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (ℓ : ℕ) : higherOrderSelfConn G.moorePenroseSymmAdj ℓ ≤ 1 := by
  rw [higherOrderSelfConn_def, selfConnectivity_def]
  have hpsd := posSemidef_one_sub_pow_moorePenroseSymmAdj G ℓ
  have hdiag : ∀ i : V, (G.moorePenroseSymmAdj ^ ℓ) i i ≤ 1 := fun i ↦ by
    have hq := hpsd.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
    have hval : star (Pi.single i (1 : ℝ)) ⬝ᵥ ((1 - G.moorePenroseSymmAdj ^ ℓ) *ᵥ Pi.single i 1) =
        1 - (G.moorePenroseSymmAdj ^ ℓ) i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, Matrix.one_apply]
    rw [hval] at hq
    linarith
  have hsum : ∑ i : V, (G.moorePenroseSymmAdj ^ ℓ) i i ≤ (Fintype.card V : ℝ) := by
    calc
      ∑ i : V, (G.moorePenroseSymmAdj ^ ℓ) i i ≤ ∑ _i : V, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hdiag i
      _ = (Fintype.card V : ℝ) := by simp
  have hinv := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card V)))
  refine hinv.trans_eq ?_
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private lemma sbm_degree_diag_ratio_bound {C_B : ℝ} (hCB : 0 ≤ C_B) :
    ∀ {n : ℕ}, 0 < n → ∀ {d_u : ℝ}, 0 < d_u → (2 * C_B / (n : ℝ)) ≤ d_u →
      ∀ {b_uu : ℝ}, 0 ≤ b_uu → b_uu ≤ C_B →
        0 < d_u - b_uu / (n : ℝ) ∧
          d_u ≤ (1 + 2 * (C_B / (n : ℝ)) / d_u) * (d_u - b_uu / (n : ℝ)) := by
  intro n hn d_u hdu0 hdu b_uu hb0 hbCB
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbuu_le : b_uu / (n : ℝ) ≤ C_B / (n : ℝ) := div_le_div_of_nonneg_right hbCB hn_pos.le
  have hc_half : C_B / (n : ℝ) ≤ d_u / 2 := by
    have : 2 * (C_B / (n : ℝ)) ≤ d_u := by simpa [mul_div_assoc] using hdu
    linarith
  have hsub_ge : d_u / 2 ≤ d_u - b_uu / (n : ℝ) := by linarith
  have hsub_pos : 0 < d_u - b_uu / (n : ℝ) := by linarith
  refine ⟨hsub_pos, ?_⟩
  have hrhs : (1 + 2 * (C_B / (n : ℝ)) / d_u) * (d_u - b_uu / (n : ℝ)) =
      d_u - b_uu / (n : ℝ) + 2 * (C_B / (n : ℝ)) * ((d_u - b_uu / (n : ℝ)) / d_u) := by
    field_simp [hdu0.ne']
  have hfrac : (1 / 2 : ℝ) ≤ (d_u - b_uu / (n : ℝ)) / d_u :=
    (le_div_iff₀ hdu0).mpr (by linarith)
  have hmul : C_B / (n : ℝ) ≤ 2 * (C_B / (n : ℝ)) * ((d_u - b_uu / (n : ℝ)) / d_u) := by
    have hnn : 0 ≤ 2 * (C_B / (n : ℝ)) := by positivity
    calc
      C_B / (n : ℝ) = 2 * (C_B / (n : ℝ)) * (1 / 2) := by ring
      _ ≤ 2 * (C_B / (n : ℝ)) * ((d_u - b_uu / (n : ℝ)) / d_u) :=
            mul_le_mul_of_nonneg_left hfrac hnn
  linarith

private lemma liftBlockMatrix_nonneg {V κ : Type*} [Fintype V] {M : Matrix κ κ ℝ}
    (hM : ∀ u v, 0 ≤ M u v) (label : V → κ) (i j : V) :
    0 ≤ liftBlockMatrix M label i j := by
  rw [liftBlockMatrix_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hM _ _)

private lemma expectedSymmNormAdjMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (i j : V) :
    0 ≤ expectedSymmNormAdjMatrix p i j := by
  rw [expectedSymmNormAdjMatrix_apply]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (expectedAdjMatrix_nonneg p i j)) (inv_nonneg.mpr (Real.sqrt_nonneg _))

private lemma sbmPiInvSqrtMat_pow_Bhat_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB_nn : ∀ u v, 0 ≤ B u v) (π : κ → ℝ) (r : ℕ) (u v : κ) :
    0 ≤ (sbmPiInvSqrtMat π * normalizedBlockMatrix B π ^ r * sbmPiInvSqrtMat π) u v := by
  rw [Matrix.mul_assoc, sbmPiInvSqrtMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hBhat_nn : ∀ a b, 0 ≤ normalizedBlockMatrix B π a b := fun a b ↦ by
    rw [normalizedBlockMatrix_apply]; positivity [hB_nn a b]
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (mul_nonneg (Matrix.pow_apply_nonneg hBhat_nn r u v) (inv_nonneg.mpr (Real.sqrt_nonneg _)))

private lemma offdiag_sum_weighted_le {V κ : Type*} [Fintype V] [DecidableEq κ]
    (f : SimpleGraph V → Matrix V V ℝ)
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (g : V → V → ℝ) (hg_nn : ∀ i j, 0 ≤ g i j) (err : ℝ) (herr_nn : 0 ≤ err)
    (h_off : ∀ i j : V, i ≠ j → ∫ G, f G i j ∂μ ≤ g i j + err)
    (y : V → κ) :
    ∫ G, weightedHomophily (f G) y ∂μ ≤
      weightedHomophily (Matrix.of g) y +
        (Fintype.card V : ℝ)⁻¹ * (∑ i : V, ∫ G, f G i i ∂μ) +
        (Fintype.card V : ℝ) * err := by
  classical
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    simp [weightedHomophily_def]
  · have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    have hV_ne : (Fintype.card V : ℝ) ≠ 0 := hV_pos.ne'
    have hweighted_eq :
        (fun G : SimpleGraph V ↦ weightedHomophily (f G) y) =
          fun G ↦ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V,
            f G i j * kroneckerDelta (y i) (y j) := by
      funext G; exact weightedHomophily_def (f G) y
    rw [hweighted_eq, integral_const_mul]
    have hsum_int :
        ∫ G, (∑ i : V, ∑ j : V, f G i j * kroneckerDelta (y i) (y j)) ∂μ =
          ∑ i : V, ∑ j : V, (∫ G, f G i j ∂μ) * kroneckerDelta (y i) (y j) := by
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
      refine Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
    rw [hsum_int]
    have hpair_le : ∀ i j : V,
        (∫ G, f G i j ∂μ) * kroneckerDelta (y i) (y j) ≤
          (g i j + err) * kroneckerDelta (y i) (y j) +
            if i = j then ∫ G, f G i i ∂μ else 0 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, kroneckerDelta_apply_eq, mul_one, mul_one]
        linarith [hg_nn i i, herr_nn]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, add_zero]
        exact mul_le_mul_of_nonneg_right (h_off i j hij) (kroneckerDelta_nonneg _ _)
    have hsum1 :
        ∑ i : V, ∑ j : V, ((g i j + err) * kroneckerDelta (y i) (y j) +
            if i = j then ∫ G, f G i i ∂μ else 0) =
          (∑ i : V, ∑ j : V, g i j * kroneckerDelta (y i) (y j)) +
            (∑ i : V, ∑ j : V, err * kroneckerDelta (y i) (y j)) +
            (∑ i : V, ∑ j : V, if i = j then ∫ G, f G i i ∂μ else 0) := by
      simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
    have herr_sum :
        ∑ i : V, ∑ j : V, err * kroneckerDelta (y i) (y j) ≤ (Fintype.card V : ℝ) ^ 2 * err := by
      calc
        ∑ i : V, ∑ j : V, err * kroneckerDelta (y i) (y j)
            ≤ ∑ _i : V, ∑ _j : V, err := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have hkd1 : kroneckerDelta (y i) (y j) ≤ 1 := by
                rw [kroneckerDelta_def]; split_ifs <;> norm_num
              exact mul_le_of_le_one_right herr_nn hkd1
        _ = (Fintype.card V : ℝ) ^ 2 * err := by simp [sq, mul_assoc]
    have hdiag_sum :
        (∑ i : V, ∑ j : V, if i = j then ∫ G, f G i i ∂μ else 0) =
          ∑ i : V, ∫ G, f G i i ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
    have hsum_le :
        ∑ i : V, ∑ j : V, (∫ G, f G i j ∂μ) * kroneckerDelta (y i) (y j) ≤
          (∑ i : V, ∑ j : V, g i j * kroneckerDelta (y i) (y j)) +
            (∑ i : V, ∫ G, f G i i ∂μ) +
            ((Fintype.card V : ℝ) ^ 2 * err) := by
      have h1 :
          ∑ i : V, ∑ j : V, (∫ G, f G i j ∂μ) * kroneckerDelta (y i) (y j) ≤
            ∑ i : V, ∑ j : V, ((g i j + err) * kroneckerDelta (y i) (y j) +
              if i = j then ∫ G, f G i i ∂μ else 0) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_le i j
      rw [hsum1, hdiag_sum] at h1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hV_pos.le)
    refine hmul.trans_eq ?_
    rw [weightedHomophily_def]
    have hof : (∑ i : V, ∑ j : V, (Matrix.of g) i j * kroneckerDelta (y i) (y j)) =
        ∑ i : V, ∑ j : V, g i j * kroneckerDelta (y i) (y j) := rfl
    rw [hof]
    field_simp [hV_ne]

private lemma offdiag_sum_total_le {V : Type*} [Fintype V]
    (f : SimpleGraph V → Matrix V V ℝ)
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (g : V → V → ℝ) (hg_nn : ∀ i j, 0 ≤ g i j) (err : ℝ) (herr_nn : 0 ≤ err)
    (h_off : ∀ i j : V, i ≠ j → ∫ G, f G i j ∂μ ≤ g i j + err) :
    ∫ G, totalConnectivity (f G) ∂μ ≤
      totalConnectivity (Matrix.of g) +
        (Fintype.card V : ℝ)⁻¹ * (∑ i : V, ∫ G, f G i i ∂μ) +
        (Fintype.card V : ℝ) * err := by
  simpa [totalConnectivity_def, weightedHomophily_def] using
    offdiag_sum_weighted_le f μ g hg_nn err herr_nn h_off (fun _ : V ↦ ())

private lemma one_add_pow_le_one_add_two_pow (k : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + u) ^ k ≤ 1 + ((2 : ℝ) ^ k - 1) * u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsq : u ^ 2 ≤ u := by nlinarith
    have hle : ((2 : ℝ) ^ k - 1) * u ^ 2 ≤ ((2 : ℝ) ^ k - 1) * u :=
      mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    calc
      (1 + u) ^ (k + 1) = (1 + u) ^ k * (1 + u) := pow_succ _ k
      _ ≤ (1 + ((2 : ℝ) ^ k - 1) * u) * (1 + u) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + (2 : ℝ) ^ k * u + ((2 : ℝ) ^ k - 1) * u ^ 2 := by ring
      _ ≤ 1 + ((2 : ℝ) ^ (k + 1) - 1) * u := by rw [pow_succ (2 : ℝ) k]; linarith

private lemma one_add_mul_one_add_pow_sub_one_le (k : ℕ) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (1 + a) * (1 + b) ^ k - 1 ≤ a + (2 : ℝ) ^ (k + 1) * b := by
  have hpow := one_add_pow_le_one_add_two_pow k hb0 hb1
  have hmul := mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ 1 + a)
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hba : a * (((2 : ℝ) ^ k - 1) * b) ≤ 1 * (((2 : ℝ) ^ k - 1) * b) :=
    mul_le_mul_of_nonneg_right ha1 (mul_nonneg (sub_nonneg.mpr h2k) hb0)
  rw [pow_succ (2 : ℝ) k]
  nlinarith [mul_nonneg (zero_le_one.trans h2k) hb0]

private lemma matrix_pow_entry_le_of_div_card {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {M : ℝ} (hM : 0 ≤ M) (hV : 0 < Fintype.card V)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_le : ∀ i j, A i j ≤ M / (Fintype.card V : ℝ)) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ i j : V, (A ^ r) i j ≤ M ^ r / (Fintype.card V : ℝ)
  | 0, hr, _, _ => absurd hr (by omega)
  | 1, _, i, j => by simpa using hA_le i j
  | r + 2, _, i, j => by
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
    have ih := matrix_pow_entry_le_of_div_card hM hV hA_nn hA_le (Nat.le_add_left 1 r)
    rw [pow_succ, Matrix.mul_apply]
    calc
      ∑ k : V, (A ^ (r + 1)) i k * A k j
          ≤ ∑ _k : V, (M ^ (r + 1) / (Fintype.card V : ℝ)) * (M / (Fintype.card V : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul (ih i k) (hA_le k j) (hA_nn k j)
              (div_nonneg (pow_nonneg hM _) (Nat.cast_nonneg _))
      _ = (Fintype.card V : ℝ) *
            ((M ^ (r + 1) / (Fintype.card V : ℝ)) * (M / (Fintype.card V : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = M ^ (r + 2) / (Fintype.card V : ℝ) := by
          rw [pow_succ M (r + 1)]; field_simp [hn_ne]

private lemma matrix_pow_sub_offdiag_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {M : ℝ} (hM : 0 ≤ M) (hV : 0 < Fintype.card V)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_le : ∀ i j, A i j ≤ M / (Fintype.card V : ℝ)) {r : ℕ}
    (hr : 1 ≤ r) {i j : V} (hij : i ≠ j) :
    (A ^ r) i j - ((Matrix.of fun a b : V ↦ if a = b then 0 else A a b) ^ r) i j ≤
      (2 * (r - 1 : ℕ) : ℝ) * M ^ r / (Fintype.card V : ℝ) ^ 2 := by
  let A_off : Matrix V V ℝ := Matrix.of fun a b ↦ if a = b then 0 else A a b
  have hAoff_nn : ∀ a b : V, 0 ≤ A_off a b := fun a b ↦ by
    by_cases hab : a = b
    · simp [A_off, hab]
    · simp [A_off, hab, hA_nn a b]
  have hAoff_le : ∀ a b : V, A_off a b ≤ A a b := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp [A_off, hA_nn a a]
    · simp [A_off, hab]
  have hpow_off_nn : ∀ k a b, 0 ≤ (A_off ^ k) a b := Matrix.pow_apply_nonneg hAoff_nn
  have hpow_off_le : ∀ k a b, (A_off ^ k) a b ≤ (A ^ k) a b :=
    matrix_pow_le_of_le hAoff_nn hAoff_le
  have hrec : ∀ k : ℕ, 1 ≤ k → ∀ a b : V, a ≠ b →
      (A ^ k) a b - (A_off ^ k) a b ≤
        (2 * (k - 1 : ℕ) : ℝ) * M ^ k / (Fintype.card V : ℝ) ^ 2 := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk a b hab
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [pow_one, pow_one, show A_off a b = A a b by simp [A_off, hab], sub_self]; simp
      · have ih' := ih hk_pos
        have hAr_le := matrix_pow_entry_le_of_div_card hM hV hA_nn hA_le hk_pos
        let nR : ℝ := (Fintype.card V : ℝ)
        have hnR_pos : 0 < nR := Nat.cast_pos.mpr hV
        have hnR_ne : nR ≠ 0 := hnR_pos.ne'
        rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
        have hterm : ∀ x : V,
            (A ^ k) a x * A x b - (A_off ^ k) a x * A_off x b =
              ((A ^ k) a x - (A_off ^ k) a x) * A x b +
                (A_off ^ k) a x * (A x b - A_off x b) := fun x ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib]
        have h_a : ((A ^ k) a a - (A_off ^ k) a a) * A a b ≤ M ^ (k + 1) / nR ^ 2 := by
          have h1 : (A ^ k) a a - (A_off ^ k) a a ≤ M ^ k / nR := by
            linarith [hAr_le a a, hpow_off_nn k a a]
          exact (mul_le_mul h1 (hA_le a b) (hA_nn a b) (by positivity)).trans_eq
            (by dsimp [nR]; rw [pow_succ M k]; field_simp [hnR_ne])
        have h_rest :
            ∑ x ∈ Finset.univ.erase a, ((A ^ k) a x - (A_off ^ k) a x) * A x b ≤
              (2 * (k - 1 : ℕ) : ℝ) * M ^ (k + 1) / nR ^ 2 := by
          have hcard_le : ((Finset.univ.erase a).card : ℝ) ≤ nR := by
            dsimp [nR]; exact_mod_cast Finset.card_le_univ (Finset.univ.erase a)
          have hsum_le : ∑ x ∈ Finset.univ.erase a, ((A ^ k) a x - (A_off ^ k) a x) * A x b ≤
              ((Finset.univ.erase a).card : ℝ) *
                (((2 * (k - 1 : ℕ) : ℝ) * M ^ k / nR ^ 2) * (M / nR)) :=
            (Finset.sum_le_sum fun x hx ↦ mul_le_mul (ih' a x (Finset.ne_of_mem_erase hx).symm)
              (hA_le x b) (hA_nn x b) (by positivity)).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul])
          refine hsum_le.trans ((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq ?_)
          rw [pow_succ M k]; field_simp [hnR_ne]
        have hsum1 : ∑ x : V, ((A ^ k) a x - (A_off ^ k) a x) * A x b ≤
            M ^ (k + 1) / nR ^ 2 + (2 * (k - 1 : ℕ) : ℝ) * M ^ (k + 1) / nR ^ 2 :=
          (Finset.add_sum_erase Finset.univ (fun x ↦ ((A ^ k) a x - (A_off ^ k) a x) * A x b)
            (Finset.mem_univ a)).symm.trans_le (add_le_add h_a h_rest)
        have hsum2 : ∑ x : V, (A_off ^ k) a x * (A x b - A_off x b) ≤ M ^ (k + 1) / nR ^ 2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b),
            Finset.sum_eq_zero fun x hx ↦ by simp [A_off, Finset.ne_of_mem_erase hx], add_zero]
          have h_b : A b b - A_off b b ≤ M / nR := by
            rw [show A_off b b = 0 by simp [A_off], sub_zero]; exact hA_le b b
          exact (mul_le_mul ((hpow_off_le k a b).trans (hAr_le a b)) h_b
            (sub_nonneg.mpr (hAoff_le b b)) (by positivity)).trans_eq
            (by dsimp [nR]; rw [pow_succ M k]; field_simp [hnR_ne])
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hk_pos
        refine (add_le_add hsum1 hsum2).trans_eq ?_
        rw [Nat.add_sub_cancel, ← hcast]; ring
  exact hrec r hr i j hij

private lemma sbm_pow_lower_matrix_bound {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] {B : Matrix κ κ ℝ} (hB : B.IsSymm) (hB_nn : ∀ u v, 0 ≤ B u v)
    {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u) (yHat : V → κ) {n : ℕ} (hn : Fintype.card V = n)
    (hn_pos : 0 < n) (h1 : ∀ u v, B u v / (n : ℝ) ≤ 1)
    (hπ : ∀ u, empClassProp yHat u = π u) {C c₁ dMean : ℝ} (hC : 0 < C) (hc₁ : 0 < c₁)
    (hdMean : 0 < dMean) (hB_ub : ∀ u v, B u v ≤ C * dMean)
    (hdeg_lb : ∀ u, c₁ * dMean ≤ sbmDegreeVec B π u)
    (hdeg_p_pos : ∀ i : V, 0 < expectedDegreeVec (sbmEdgeProb B hB yHat n) i)
    {r : ℕ} (hr : 1 ≤ r) :
    let Mblk := sbmPiInvSqrtMat π * normalizedBlockMatrix B π ^ r * sbmPiInvSqrtMat π
    let p := sbmEdgeProb B hB yHat n
    (∀ i : V, liftBlockMatrix Mblk yHat i i ≤ (C / c₁) ^ r / (Fintype.card V : ℝ)) ∧
    (∀ i j : V, i ≠ j →
      liftBlockMatrix Mblk yHat i j -
        (2 * (r - 1 : ℕ) : ℝ) * (C / c₁) ^ r / (Fintype.card V : ℝ) ^ 2 ≤
          (expectedSymmNormAdjMatrix p ^ r) i j) := by
  intro Mblk p
  have hV_pos : 0 < Fintype.card V := hn.symm ▸ hn_pos
  have hnR_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV_pos
  have hnR_ne : (Fintype.card V : ℝ) ≠ 0 := hnR_pos.ne'
  have h0' : ∀ u v, 0 ≤ B u v / (n : ℝ) := fun u v ↦ div_nonneg (hB_nn u v) (Nat.cast_nonneg _)
  let A_blk := liftClassDiag (fun u ↦ (Real.sqrt (sbmDegreeVec B π u))⁻¹) yHat *
      sbmBlockExpectedAdj B yHat *
      liftClassDiag (fun u ↦ (Real.sqrt (sbmDegreeVec B π u))⁻¹) yHat
  have hAblk_val : ∀ a b : V, A_blk a b =
      (Real.sqrt (sbmDegreeVec B π (yHat a)))⁻¹ * sbmBlockExpectedAdj B yHat a b *
        (Real.sqrt (sbmDegreeVec B π (yHat b)))⁻¹ := fun a b ↦ by
    have hsbm : sbmBlockExpectedAdj B yHat = liftBlockMatrix B yHat := by
      ext x y; rw [sbmBlockExpectedAdj_apply, liftBlockMatrix_apply]
    have hAblk_lift : A_blk = liftBlockMatrix
        (Matrix.diagonal (fun u ↦ (Real.sqrt (sbmDegreeVec B π u))⁻¹) * B *
          Matrix.diagonal (fun u ↦ (Real.sqrt (sbmDegreeVec B π u))⁻¹)) yHat := by
      dsimp [A_blk]; rw [hsbm, liftClassDiag_mul_liftBlockMatrix, liftBlockMatrix_mul_liftClassDiag]
    rw [hAblk_lift, liftBlockMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      sbmBlockExpectedAdj_apply]
    ring
  have hAblk_nn : ∀ a b : V, 0 ≤ A_blk a b := fun a b ↦ by
    rw [hAblk_val, sbmBlockExpectedAdj_apply]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (mul_nonneg (inv_nonneg.mpr hnR_pos.le) (hB_nn _ _))) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hAblk_le : ∀ a b : V, A_blk a b ≤ (C / c₁) / (Fintype.card V : ℝ) := fun a b ↦ by
    rw [hAblk_val, sbmBlockExpectedAdj_apply]
    have hda : (Real.sqrt (sbmDegreeVec B π (yHat a)))⁻¹ ≤ (Real.sqrt (c₁ * dMean))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc₁ hdMean)) (Real.sqrt_le_sqrt (hdeg_lb (yHat a)))
    have hdb : (Real.sqrt (sbmDegreeVec B π (yHat b)))⁻¹ ≤ (Real.sqrt (c₁ * dMean))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc₁ hdMean)) (Real.sqrt_le_sqrt (hdeg_lb (yHat b)))
    have hBab : (Fintype.card V : ℝ)⁻¹ * B (yHat a) (yHat b) ≤
        (Fintype.card V : ℝ)⁻¹ * (C * dMean) :=
      mul_le_mul_of_nonneg_left (hB_ub _ _) (inv_nonneg.mpr hnR_pos.le)
    refine (mul_le_mul (mul_le_mul hda hBab
      (mul_nonneg (inv_nonneg.mpr hnR_pos.le) (hB_nn _ _)) (by positivity)) hdb
      (by positivity) (by positivity)).trans_eq ?_
    have hsq : (Real.sqrt (c₁ * dMean))⁻¹ * (Real.sqrt (c₁ * dMean))⁻¹ = (c₁ * dMean)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (mul_pos hc₁ hdMean).le]
    rw [mul_right_comm, hsq]
    field_simp [hc₁.ne', hdMean.ne', hnR_ne]
  let A_off : Matrix V V ℝ := Matrix.of fun a b ↦ if a = b then 0 else A_blk a b
  have hAoff_nn : ∀ a b : V, 0 ≤ A_off a b := fun a b ↦ by
    by_cases hab : a = b
    · simp [A_off, hab]
    · simp [A_off, hab, hAblk_nn a b]
  have hAoff_le_p : ∀ a b : V, A_off a b ≤ expectedSymmNormAdjMatrix p a b := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp only [A_off, Matrix.of_apply, ↓reduceIte]
      exact expectedSymmNormAdjMatrix_nonneg p a a
    · rw [show A_off a b = A_blk a b by simp [A_off, hab], hAblk_val,
        expectedSymmNormAdjMatrix_apply,
        expectedAdjMatrix_sbmEdgeProb_apply_of_ne hB yHat hn h0' h1 hab]
      have hdeg_le : ∀ k : V, expectedDegreeVec p k ≤ sbmDegreeVec B π (yHat k) := fun k ↦ by
        rw [expectedDegreeVec_sbmEdgeProb_apply hB π yHat hn h0' h1 hπ k]
        linarith [h0' (yHat k) (yHat k)]
      have hsqrt_le : ∀ k : V,
          (Real.sqrt (sbmDegreeVec B π (yHat k)))⁻¹ ≤ (Real.sqrt (expectedDegreeVec p k))⁻¹ :=
        fun k ↦ inv_anti₀ (Real.sqrt_pos.mpr (hdeg_p_pos k)) (Real.sqrt_le_sqrt (hdeg_le k))
      have hnn_adj : 0 ≤ sbmBlockExpectedAdj B yHat a b := by
        rw [sbmBlockExpectedAdj_apply]; exact mul_nonneg (inv_nonneg.mpr hnR_pos.le) (hB_nn _ _)
      exact mul_le_mul (mul_le_mul (hsqrt_le a) le_rfl hnn_adj (by positivity))
        (hsqrt_le b) (by positivity) (by positivity)
  have hAblk_pow : A_blk ^ r = liftBlockMatrix Mblk yHat :=
    pow_sbmBlockNormOp_eq_lift B π hπ_pos yHat hπ hr
  have hCc : 0 ≤ C / c₁ := div_nonneg hC.le hc₁.le
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [← hAblk_pow]; exact matrix_pow_entry_le_of_div_card hCc hV_pos hAblk_nn hAblk_le hr i i
  · have hdiff := matrix_pow_sub_offdiag_pow_le hCc hV_pos hAblk_nn hAblk_le hr hij
    have hpow_le := matrix_pow_le_of_le hAoff_nn hAoff_le_p r i j
    rw [hAblk_pow] at hdiff; dsimp [A_off] at hpow_le; linarith

private lemma offdiag_sum_weighted_ge {V κ : Type*} [Fintype V] [Nonempty V] [DecidableEq κ]
    (f : SimpleGraph V → Matrix V V ℝ) (hf_nn : ∀ G i j, 0 ≤ f G i j)
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (g : V → V → ℝ) (hg_nn : ∀ i j, 0 ≤ g i j)
    {α err_off diag_bd : ℝ} (hα1 : α ≤ 1) (herr : 0 ≤ err_off)
    (hdiag : ∀ i : V, g i i ≤ diag_bd)
    (h_off : ∀ i j : V, i ≠ j → α * g i j - err_off ≤ ∫ G, f G i j ∂μ)
    (y : V → κ) :
    α * weightedHomophily (Matrix.of g) y - (diag_bd + (Fintype.card V : ℝ) * err_off) ≤
      ∫ G, weightedHomophily (f G) y ∂μ := by
  classical
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 := hV_pos.ne'
  have hweighted_eq : (fun G : SimpleGraph V ↦ weightedHomophily (f G) y) = fun G ↦
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, f G i j * kroneckerDelta (y i) (y j) := by
    funext G; exact weightedHomophily_def (f G) y
  have hsum_int : ∫ G, (∑ i : V, ∑ j : V, f G i j * kroneckerDelta (y i) (y j)) ∂μ =
      ∑ i : V, ∑ j : V, (∫ G, f G i j ∂μ) * kroneckerDelta (y i) (y j) := by
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
  have hpair_ge : ∀ i j : V,
      α * g i j * kroneckerDelta (y i) (y j) - (err_off + if i = j then diag_bd else 0) ≤
        (∫ G, f G i j ∂μ) * kroneckerDelta (y i) (y j) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, kroneckerDelta_apply_eq, mul_one, mul_one]
      have hf_int_nn : 0 ≤ ∫ G, f G i i ∂μ := integral_nonneg fun G ↦ hf_nn G i i
      have hdiag_i : α * g i i ≤ diag_bd :=
        (mul_le_mul hα1 (hdiag i) (hg_nn i i) zero_le_one).trans_eq (one_mul _)
      linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, add_zero]
      have hkd1 : kroneckerDelta (y i) (y j) ≤ 1 := by
        rw [kroneckerDelta_def]; split_ifs <;> norm_num
      have h1 := mul_le_mul_of_nonneg_right (h_off i j hij) (kroneckerDelta_nonneg (y i) (y j))
      have herr_kd : err_off * kroneckerDelta (y i) (y j) ≤ err_off :=
        mul_le_of_le_one_right herr hkd1
      linarith
  have hdiag_sum :
      (∑ i : V, ∑ j : V, if i = j then diag_bd else 0) = (Fintype.card V : ℝ) * diag_bd := by
    have h1 : ∀ i : V, (∑ j : V, if i = j then diag_bd else 0) = diag_bd := fun i ↦ by
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have herr_sum : (∑ _i : V, ∑ _j : V, err_off) = (Fintype.card V : ℝ) ^ 2 * err_off := by
    simp [sq, mul_assoc]
  have hmul_a : ∑ i : V, ∑ j : V, α * g i j * kroneckerDelta (y i) (y j) =
      α * ∑ i : V, ∑ j : V, g i j * kroneckerDelta (y i) (y j) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have hsum_ge : α * (∑ i : V, ∑ j : V, g i j * kroneckerDelta (y i) (y j)) -
      ((Fintype.card V : ℝ) ^ 2 * err_off + (Fintype.card V : ℝ) * diag_bd) ≤
        ∑ i : V, ∑ j : V, (∫ G, f G i j ∂μ) * kroneckerDelta (y i) (y j) := by
    have hle : ∑ i : V, ∑ j : V,
        (α * g i j * kroneckerDelta (y i) (y j) - (err_off + if i = j then diag_bd else 0)) ≤
          ∑ i : V, ∑ j : V, (∫ G, f G i j ∂μ) * kroneckerDelta (y i) (y j) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_ge i j
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hle
    rwa [hmul_a, herr_sum, hdiag_sum] at hle
  rw [hweighted_eq, integral_const_mul, hsum_int, weightedHomophily_def]
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hV_pos.le)
  refine le_trans (le_of_eq ?_) hmul
  dsimp only [Matrix.of_apply]
  field_simp [hV_ne]; ring

private lemma offdiag_sum_total_ge {V : Type*} [Fintype V] [Nonempty V]
    (f : SimpleGraph V → Matrix V V ℝ) (hf_nn : ∀ G i j, 0 ≤ f G i j)
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (g : V → V → ℝ) (hg_nn : ∀ i j, 0 ≤ g i j)
    {α err_off diag_bd : ℝ} (hα1 : α ≤ 1) (herr : 0 ≤ err_off)
    (hdiag : ∀ i : V, g i i ≤ diag_bd)
    (h_off : ∀ i j : V, i ≠ j → α * g i j - err_off ≤ ∫ G, f G i j ∂μ) :
    α * totalConnectivity (Matrix.of g) - (diag_bd + (Fintype.card V : ℝ) * err_off) ≤
      ∫ G, totalConnectivity (f G) ∂μ := by
  simpa [totalConnectivity_def, weightedHomophily_def] using
    offdiag_sum_weighted_ge f hf_nn μ g hg_nn hα1 herr hdiag h_off (fun _ : V ↦ ())

private lemma sbm_target_homophily_mem_Icc {V κ : Type*} [Fintype V] [Nonempty V]
    [Fintype κ] [DecidableEq κ] {B : Matrix κ κ ℝ} (hB : B.IsSymm)
    (hB_nn : ∀ u v, 0 ≤ B u v) {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u)
    (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (y yHat : V → κ)
    (hπ : ∀ u, empClassProp yHat u = π u) (ℓ : ℕ) :
    0 ≤ ((confusionMatrix y yHat)ᵀ * sbmPiInvSqrtMat π * normalizedBlockMatrix B π ^ ℓ *
        sbmPiInvSqrtMat π * confusionMatrix y yHat).trace ∧
      ((confusionMatrix y yHat)ᵀ * sbmPiInvSqrtMat π * normalizedBlockMatrix B π ^ ℓ *
        sbmPiInvSqrtMat π * confusionMatrix y yHat).trace ≤ 1 := by
  let Mblk := sbmPiInvSqrtMat π * normalizedBlockMatrix B π ^ ℓ * sbmPiInvSqrtMat π
  have hMblk_nn : ∀ u v, 0 ≤ Mblk u v := sbmPiInvSqrtMat_pow_Bhat_nonneg hB_nn π ℓ
  have hnn : 0 ≤ ((confusionMatrix y yHat)ᵀ * sbmPiInvSqrtMat π * normalizedBlockMatrix B π ^ ℓ *
      sbmPiInvSqrtMat π * confusionMatrix y yHat).trace := by
    have heq : ((confusionMatrix y yHat)ᵀ * sbmPiInvSqrtMat π * normalizedBlockMatrix B π ^ ℓ *
        sbmPiInvSqrtMat π * confusionMatrix y yHat).trace =
        weightedHomophily (liftBlockMatrix Mblk yHat) y := by
      rw [weightedHomophily_liftBlockMatrix_eq_trace]; dsimp [Mblk]; simp only [Matrix.mul_assoc]
    rw [heq, weightedHomophily_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (liftBlockMatrix_nonneg hMblk_nn yHat i j) (kroneckerDelta_nonneg _ _))
  have hC_row_le : ∀ u v : κ, confusionMatrix y yHat u v ≤ π u := fun u v ↦ by
    rw [← hπ u, ← sum_confusionMatrix_row y yHat u]
    exact Finset.single_le_sum (fun w _ ↦ confusionMatrix_nonneg y yHat u w) (Finset.mem_univ v)
  have hmul_mat : (confusionMatrix y yHat)ᵀ * sbmPiInvMat π =
      Matrix.of fun v u ↦ confusionMatrix y yHat u v * (π u)⁻¹ := by
    ext v u; rw [sbmPiInvMat_def, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply]
  have htr_pi_le :
      ((confusionMatrix y yHat)ᵀ * sbmPiInvMat π * confusionMatrix y yHat).trace ≤ 1 := by
    have htr_eq : ((confusionMatrix y yHat)ᵀ * sbmPiInvMat π * confusionMatrix y yHat).trace =
        ∑ v : κ, ∑ u : κ, confusionMatrix y yHat u v * (π u)⁻¹ * confusionMatrix y yHat u v := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, hmul_mat]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [Matrix.of_apply]
    rw [htr_eq]
    have hterm_le : ∀ v u : κ,
        confusionMatrix y yHat u v * (π u)⁻¹ * confusionMatrix y yHat u v ≤
          confusionMatrix y yHat u v := fun v u ↦ by
      have hratio : confusionMatrix y yHat u v * (π u)⁻¹ ≤ 1 :=
        (mul_le_mul_of_nonneg_right (hC_row_le u v) (inv_nonneg.mpr (hπ_pos u).le)).trans_eq
          (mul_inv_cancel₀ (hπ_pos u).ne')
      exact mul_le_of_le_one_left (confusionMatrix_nonneg y yHat u v) hratio
    calc ∑ v : κ, ∑ u : κ, confusionMatrix y yHat u v * (π u)⁻¹ * confusionMatrix y yHat u v
        ≤ ∑ v : κ, ∑ u : κ, confusionMatrix y yHat u v :=
          Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u _ ↦ hterm_le v u
      _ = ∑ u : κ, ∑ v : κ, confusionMatrix y yHat u v := Finset.sum_comm
      _ = 1 := sum_confusionMatrix_eq_one y yHat
  exact ⟨hnn, (imperfect_labels_confusionMatrix_le hB hB_nn hπ_pos hd_pos ℓ y yHat).trans
    htr_pi_le⟩

private lemma sbm_target_totalConn_mem_Icc {V κ : Type*} [Fintype V] [Nonempty V]
    [Fintype κ] [DecidableEq κ] {B : Matrix κ κ ℝ} (hB : B.IsSymm)
    (hB_nn : ∀ u v, 0 ≤ B u v) {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u)
    (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (yHat : V → κ)
    (hπ : ∀ u, empClassProp yHat u = π u) (ℓ : ℕ) :
    0 ≤ (∑ u : κ, ∑ v : κ, Real.sqrt (π u) *
        (normalizedBlockMatrix B π ^ ℓ) u v * Real.sqrt (π v)) ∧
      (∑ u : κ, ∑ v : κ, Real.sqrt (π u) *
        (normalizedBlockMatrix B π ^ ℓ) u v * Real.sqrt (π v)) ≤ 1 := by
  have hBhat_nn : ∀ a b, 0 ≤ normalizedBlockMatrix B π a b := fun a b ↦ by
    rw [normalizedBlockMatrix_apply]; positivity [hB_nn a b]
  have hnn : 0 ≤ ∑ u : κ, ∑ v : κ, Real.sqrt (π u) *
      (normalizedBlockMatrix B π ^ ℓ) u v * Real.sqrt (π v) :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Matrix.pow_apply_nonneg hBhat_nn ℓ u v))
        (Real.sqrt_nonneg _)
  let x : κ → ℝ := fun u ↦ Real.sqrt (π u)
  have hquad : (∑ u : κ, ∑ v : κ, Real.sqrt (π u) *
      (normalizedBlockMatrix B π ^ ℓ) u v * Real.sqrt (π v)) =
      x ⬝ᵥ ((normalizedBlockMatrix B π ^ ℓ) *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, x]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hx_norm : x ⬝ᵥ x = 1 := by
    simp only [dotProduct, x]
    have hsq : ∀ u : κ, Real.sqrt (π u) * Real.sqrt (π u) = π u := fun u ↦
      Real.mul_self_sqrt (hπ_pos u).le
    simp_rw [hsq, ← hπ]
    exact sum_empClassProp_eq_one yHat
  have hpsd := dotProduct_mulVec_one_sub_pow_normalizedBlockMatrix_nonneg hB hB_nn hπ_pos hd_pos ℓ x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hx_norm, ← hquad, sub_nonneg] at hpsd
  exact ⟨hnn, hpsd⟩

end SbmHelpers

/-! ### 2. `theorem:sbm_higher_order_homophily` (`eq:expected_l_homophily_approx`) -/

section SbmHigherOrderHomophily

/-- Theorem `theorem:sbm_higher_order_homophily` (`main.tex:1315–1329`,
`eq:expected_l_homophily_approx` `L657–662`, with repaired `Bhat ^ ℓ` exponent and sharp diagonal
self-connectivity decay bound): for a sequence of sparse SBMs `(V n, B n, π n, yHat n, y n)` with
bounded condition numbers and `(max 1 ⟨d_n⟩)^(2ℓ) = o(|V n|)` (`1 ≤ ℓ`), asymptotically whenever
`1 ≤ expectedMeanDegree (p n)`:
1. `|E[higherOrderHomophily (G.moorePenroseSymmAdj) ℓ (y n)] -
   Tr(C_nᵀ Π_n⁻¹/² Bhat_n ^ ℓ Π_n⁻¹/² C_n)| ≤ K ⟨d_n⟩⁻¹`;
2. `|E[higherOrderTotalConn (G.moorePenroseSymmAdj) ℓ] -
   ∑ u v, √(π_n u) * (Bhat_n ^ ℓ) u v * √(π_n v)| ≤ K ⟨d_n⟩⁻¹`;
3. `E[higherOrderSelfConn (G.moorePenroseSymmAdj) ℓ] ≤ K_self * (⟨d_n⟩⁻¹ ^ ((ℓ + 1) / 2) +
   |V n|⁻¹)` (and `≤ 1` deterministically for every graph). -/
theorem sbm_higher_order_homophily_bounds {V κ : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    {B : ∀ n, Matrix (κ n) (κ n) ℝ} (hB : ∀ n, (B n).IsSymm)
    (π : ∀ n, κ n → ℝ) (y yHat : ∀ n, V n → κ n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hcard : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop)
    (hB_nn : ∀ᶠ n in atTop, ∀ u v : κ n, 0 ≤ B n u v)
    (hB_le_n : ∀ᶠ n in atTop, ∀ u v : κ n, B n u v ≤ (Fintype.card (V n) : ℝ))
    (hπ_pos : ∀ᶠ n in atTop, ∀ u : κ n, 0 < π n u)
    (hπ_emp : ∀ᶠ n in atTop, ∀ u : κ n, empClassProp (yHat n) u = π n u)
    (hd_pos : ∀ᶠ n in atTop, 0 < sbmMeanDegree (B n) (π n))
    (hB_deg : ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ u v : κ n,
      B n u v ≤ C * sbmMeanDegree (B n) (π n))
    (hdeg_cmp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ᶠ n in atTop, ∀ u : κ n,
      c₁ * sbmMeanDegree (B n) (π n) ≤ sbmDegreeVec (B n) (π n) u ∧
      sbmDegreeVec (B n) (π n) u ≤ c₂ * sbmMeanDegree (B n) (π n))
    (hmean_o : (fun n ↦ sbmMeanDegree (B n) (π n)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ))
    (hdeg2l : (fun n ↦ (max 1 (expectedMeanDegree
      (sbmEdgeProb (B n) (hB n) (yHat n) (Fintype.card (V n))))) ^ (2 * ℓ)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ)) :
    let p := fun n ↦ sbmEdgeProb (B n) (hB n) (yHat n) (Fintype.card (V n))
    ∃ K K_self : ℝ,
      0 < K ∧ 0 < K_self ∧
      (∀ n (G : SimpleGraph (V n)), higherOrderSelfConn G.moorePenroseSymmAdj ℓ ≤ 1) ∧
      ∀ᶠ n in atTop, 1 ≤ expectedMeanDegree (p n) →
        |∫ G, higherOrderHomophily G.moorePenroseSymmAdj ℓ (y n)
            ∂(inhomogeneousRandomMeasure (V n) (p n)) -
          ((confusionMatrix (y n) (yHat n))ᵀ * sbmPiInvSqrtMat (π n) *
            normalizedBlockMatrix (B n) (π n) ^ ℓ * sbmPiInvSqrtMat (π n) *
            confusionMatrix (y n) (yHat n)).trace| ≤
          K * (expectedMeanDegree (p n))⁻¹ ∧
        |∫ G, higherOrderTotalConn G.moorePenroseSymmAdj ℓ
            ∂(inhomogeneousRandomMeasure (V n) (p n)) -
          (∑ u : κ n, ∑ v : κ n, Real.sqrt (π n u) *
            (normalizedBlockMatrix (B n) (π n) ^ ℓ) u v * Real.sqrt (π n v))| ≤
          K * (expectedMeanDegree (p n))⁻¹ ∧
        ∫ G, higherOrderSelfConn G.moorePenroseSymmAdj ℓ
            ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
          K_self * ((expectedMeanDegree (p n))⁻¹ ^ ((ℓ + 1) / 2) +
            (Fintype.card (V n) : ℝ)⁻¹) := by
  intro p
  have hsp : IsSparseEnsemble V p :=
    isSparseEnsemble_sbmEdgeProb hB π yHat hcard hB_nn hB_le_n hπ_pos hπ_emp hd_pos hB_deg
      hdeg_cmp hmean_o
  obtain ⟨K_ε, K_off, hK_ε, hK_off, h_off⟩ := sparse_offdiag_pow_general_le hℓ hsp hdeg2l
  obtain ⟨K_b, hK_b, h_bd_ge⟩ := setIntegral_pow_moorePenroseSymmAdj_boundary_ge hℓ hsp
  rcases hB_deg with ⟨C, hC, hB_C⟩
  rcases hdeg_cmp with ⟨c₁, _, hc₁, _, hc_ev⟩
  rcases (isSparseEnsemble_def V p).mp hsp with
    ⟨_, _, hdeg_p_pos_ev, ⟨C', hC', hA_le_ev⟩, ⟨c₁', _, hc₁', _, hdeg_sp_ev⟩, _⟩
  obtain ⟨K_self, hK_self, hdiag_unif⟩ :=
    SimpleGraph.exists_integral_pow_moorePenroseSymmAdj_diag_le hℓ hC' (half_pos hc₁')
  let θ : ℕ → ℝ := fun n ↦ (2 * C / c₁) * (Fintype.card (V n) : ℝ)⁻¹
  have hθ_nn : ∀ n, 0 ≤ θ n := fun n ↦ by
    dsimp [θ]; exact mul_nonneg (by positivity) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hθ_lim : Tendsto θ atTop (𝓝 0) := by
    dsimp [θ]; simpa using (tendsto_inv_atTop_zero.comp hcard).const_mul (2 * C / c₁)
  let K_mult : ℝ := K_ε + (2 : ℝ) ^ (ℓ + 1) * (2 * C / c₁)
  let K_up : ℝ := K_mult + 2 * K_self + K_off
  let K_lo : ℝ := 2 * K_b + (2 * (ℓ : ℝ) + 1) * (C / c₁) ^ ℓ
  let K : ℝ := max K_up K_lo
  have hK_mult_pos : 0 < K_mult := by dsimp [K_mult]; positivity
  have hK_up_pos : 0 < K_up := by dsimp [K_up]; positivity
  have hK_lo_pos : 0 < K_lo := by dsimp [K_lo]; positivity
  refine ⟨K, K_self, lt_of_lt_of_le hK_up_pos (le_max_left _ _), hK_self,
    fun n G ↦ selfConn_le_one G ℓ, ?_⟩
  have hcard_pos : ∀ᶠ n in atTop, 0 < Fintype.card (V n) :=
    (hcard.eventually_gt_atTop 0).mono fun n hn ↦ Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hn)
  have hdeg2l_le : ∀ᶠ n in atTop,
      (max 1 (expectedMeanDegree (p n))) ^ (2 * ℓ) ≤ (Fintype.card (V n) : ℝ) := by
    refine (hdeg2l.bound zero_lt_one).mono fun n hn ↦ ?_
    have h0 : 0 ≤ (max 1 (expectedMeanDegree (p n))) ^ (2 * ℓ) :=
      pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
    simpa [p, one_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (Nat.cast_nonneg _)] using hn
  have hsmall_eps_theta : ∀ᶠ n in atTop, K_ε * (Fintype.card (V n) : ℝ)⁻¹ ≤ 1 ∧ θ n ≤ 1 :=
    (((by simpa using (tendsto_inv_atTop_zero.comp hcard).const_mul K_ε :
        Tendsto (fun n ↦ K_ε * (Fintype.card (V n) : ℝ)⁻¹) atTop (𝓝 0)).eventually
        (Iio_mem_nhds zero_lt_one)).mono (fun _ h ↦ h.le)).and
      ((hθ_lim.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le)
  have hC_small : ∀ᶠ n in atTop, 2 * C / (Fintype.card (V n) : ℝ) ≤ c₁ :=
    ((by simpa using (tendsto_const_nhds (x := 2 * C)).div_atTop hcard :
      Tendsto (fun n ↦ 2 * C / (Fintype.card (V n) : ℝ)) atTop (𝓝 0)).eventually
      (Iio_mem_nhds hc₁)).mono fun _ h ↦ h.le
  have hC'_small : ∀ᶠ n in atTop, ((ℓ + 1 : ℕ) : ℝ) * C' / (Fintype.card (V n) : ℝ) ≤ c₁' / 2 :=
    ((by simpa using (tendsto_const_nhds (x := ((ℓ + 1 : ℕ) : ℝ) * C')).div_atTop hcard :
      Tendsto (fun n ↦ ((ℓ + 1 : ℕ) : ℝ) * C' / (Fintype.card (V n) : ℝ)) atTop (𝓝 0)).eventually
      (Iio_mem_nhds (half_pos hc₁'))).mono fun _ h ↦ h.le
  have hsp_ev := hdeg_p_pos_ev.and (hA_le_ev.and hdeg_sp_ev)
  have hsbm_ev := hB_nn.and (hB_le_n.and (hπ_pos.and (hπ_emp.and (hd_pos.and (hB_C.and hc_ev)))))
  filter_upwards [h_off, h_bd_ge, hcard_pos, hdeg2l_le, hsmall_eps_theta, hC_small, hC'_small,
    hsp_ev, hsbm_ev] with
    n hn_off hn_bd_ge hn_pos hdeg2l_n ⟨hKeps1, hθ1⟩ hCs hC's ⟨hdeg_p_pos, hA_sp, hdeg_sp⟩
    ⟨hBnn, hB1, hπpos, hπemp, hdpos, hBC, hcev⟩ h1d
  let μ := inhomogeneousRandomMeasure (V n) (p n)
  let d : ℝ := expectedMeanDegree (p n)
  let nR : ℝ := (Fintype.card (V n) : ℝ)
  have hd_pos_p : 0 < d := zero_lt_one.trans_le h1d
  have hnR_pos : 0 < nR := Nat.cast_pos.mpr hn_pos
  have hnR_ne : nR ≠ 0 := hnR_pos.ne'
  have hd_pow_2l_le : d ^ (2 * ℓ) ≤ nR := by simpa [d, nR, max_eq_right h1d] using hdeg2l_n
  have hnR_inv_le_d_inv : nR⁻¹ ≤ d⁻¹ :=
    inv_anti₀ hd_pos_p ((by simpa using pow_le_pow_right₀ h1d (by omega : 1 ≤ 2 * ℓ) :
      d ≤ d ^ (2 * ℓ)).trans hd_pow_2l_le)
  have hd_pow_div_nR_le : d ^ (ℓ - 1) / nR ≤ d⁻¹ := by
    have h1 : d ^ ℓ / nR ≤ 1 := (div_le_one hnR_pos).mpr
      ((pow_le_pow_right₀ h1d (by omega : ℓ ≤ 2 * ℓ)).trans hd_pow_2l_le)
    have hrew : d ^ (ℓ - 1) / nR = d⁻¹ * (d ^ ℓ / nR) := by
      have hl_eq : d ^ ℓ = d ^ (ℓ - 1) * d := by rw [← pow_succ, Nat.sub_add_cancel hℓ]
      rw [hl_eq]; field_simp [hd_pos_p.ne']
    exact hrew ▸ mul_le_of_le_one_right (inv_nonneg.mpr hd_pos_p.le) h1
  have h1' : ∀ u v, B n u v / nR ≤ 1 := fun u v ↦ (div_le_one hnR_pos).mpr (hB1 u v)
  have hd_u_pos : ∀ u : κ n, 0 < sbmDegreeVec (B n) (π n) u := fun u ↦ by
    have := (hcev u).1; have : 0 < c₁ * sbmMeanDegree (B n) (π n) := mul_pos hc₁ hdpos; linarith
  have hdeg_lb : ∀ u : κ n, sbmDegreeVec (B n) (π n) u ≤
      (1 + θ n) * (sbmDegreeVec (B n) (π n) u - B n u u / nR) := fun u ↦ by
    let C_B : ℝ := C * sbmMeanDegree (B n) (π n)
    have hCB_nn : 0 ≤ C_B := mul_nonneg hC.le hdpos.le
    have hdu_bd : 2 * C_B / nR ≤ sbmDegreeVec (B n) (π n) u := by
      calc 2 * C_B / nR = (2 * C / nR) * sbmMeanDegree (B n) (π n) := by dsimp [C_B]; ring
        _ ≤ c₁ * sbmMeanDegree (B n) (π n) := mul_le_mul_of_nonneg_right hCs hdpos.le
        _ ≤ sbmDegreeVec (B n) (π n) u := (hcev u).1
    have hrat := (sbm_degree_diag_ratio_bound hCB_nn hn_pos (hd_u_pos u) hdu_bd
      (hBnn u u) (hBC u u)).2
    have hθ_ge : 2 * (C_B / nR) / sbmDegreeVec (B n) (π n) u ≤ θ n := by
      calc 2 * (C_B / nR) / sbmDegreeVec (B n) (π n) u
          ≤ 2 * (C_B / nR) / (c₁ * sbmMeanDegree (B n) (π n)) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hc₁ hdpos) (hcev u).1
        _ = θ n := by dsimp [θ, C_B, nR]; field_simp [hdpos.ne', hc₁.ne']
    exact hrat.trans (mul_le_mul_of_nonneg_right (by linarith)
      (sbm_degree_diag_ratio_bound hCB_nn hn_pos (hd_u_pos u) hdu_bd (hBnn u u) (hBC u u)).1.le)
  let Mblk : Matrix (κ n) (κ n) ℝ :=
    sbmPiInvSqrtMat (π n) * normalizedBlockMatrix (B n) (π n) ^ ℓ * sbmPiInvSqrtMat (π n)
  let Target_h : ℝ :=
    ((confusionMatrix (y n) (yHat n))ᵀ * sbmPiInvSqrtMat (π n) *
      normalizedBlockMatrix (B n) (π n) ^ ℓ * sbmPiInvSqrtMat (π n) *
      confusionMatrix (y n) (yHat n)).trace
  let Target_tau : ℝ :=
    ∑ u : κ n, ∑ v : κ n, Real.sqrt (π n u) *
      (normalizedBlockMatrix (B n) (π n) ^ ℓ) u v * Real.sqrt (π n v)
  obtain ⟨_, hTh_le1⟩ :=
    sbm_target_homophily_mem_Icc (hB n) hBnn hπpos hd_u_pos (y n) (yHat n) hπemp ℓ
  obtain ⟨_, hTtau_le1⟩ :=
    sbm_target_totalConn_mem_Icc (hB n) hBnn hπpos hd_u_pos (yHat n) hπemp ℓ
  have hMblk_nn : ∀ u v, 0 ≤ Mblk u v := sbmPiInvSqrtMat_pow_Bhat_nonneg hBnn (π n) ℓ
  have hself_eq :
      nR⁻¹ * (∑ i : V n, ∫ G, (G.moorePenroseSymmAdj ^ ℓ) i i ∂μ) =
        ∫ G, higherOrderSelfConn G.moorePenroseSymmAdj ℓ ∂μ := by
    have hsc : (fun G : SimpleGraph (V n) ↦ higherOrderSelfConn G.moorePenroseSymmAdj ℓ) =
        fun G ↦ nR⁻¹ * ∑ i : V n, (G.moorePenroseSymmAdj ^ ℓ) i i := by
      funext G; rw [higherOrderSelfConn_def, selfConnectivity_def]
    rw [hsc, integral_const_mul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have hdiag_ext : ∀ U : Finset (V n), U.card ≤ ℓ + 1 → ∀ u ∈ U,
      c₁' / 2 * d ≤ extExpectedDeg (p n) U u := fun U hU u hu ↦ by
    have hsum_U : ∑ x ∈ U, expectedAdjMatrix (p n) u x ≤ (c₁' / 2) * d := by
      calc ∑ x ∈ U, expectedAdjMatrix (p n) u x
          ≤ ∑ _x ∈ U, (C' * d / nR) := Finset.sum_le_sum fun x _ ↦ hA_sp u x
        _ = (U.card : ℝ) * (C' * d / nR) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((ℓ + 1 : ℕ) : ℝ) * (C' * d / nR) := mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr hU) (div_nonneg (mul_nonneg hC'.le hd_pos_p.le) hnR_pos.le)
        _ = (((ℓ + 1 : ℕ) : ℝ) * C' / nR) * d := by ring
        _ ≤ (c₁' / 2) * d := mul_le_mul_of_nonneg_right hC's hd_pos_p.le
    have := extExpectedDeg_add_sum_eq_expectedDegreeVec (p n) hu
    linarith [(hdeg_sp u).1]
  have hself_bd :
      ∫ G, higherOrderSelfConn G.moorePenroseSymmAdj ℓ ∂μ ≤
        K_self * (d⁻¹ ^ ((ℓ + 1) / 2) + nR⁻¹) := by
    rw [← hself_eq]
    have hsum_bd : ∑ i : V n, ∫ G, (G.moorePenroseSymmAdj ^ ℓ) i i ∂μ ≤
        nR * (K_self * (d⁻¹ ^ ((ℓ + 1) / 2) + nR⁻¹)) :=
      (Finset.sum_le_sum fun i _ ↦ hdiag_unif (p n) h1d hn_pos hA_sp hdiag_ext i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hnR_pos.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hnR_ne, one_mul])
  have hself_le_2 :
      ∫ G, higherOrderSelfConn G.moorePenroseSymmAdj ℓ ∂μ ≤ 2 * K_self * d⁻¹ := by
    have hpow_le : d⁻¹ ^ ((ℓ + 1) / 2) ≤ d⁻¹ :=
      (pow_le_pow_of_le_one (inv_nonneg.mpr hd_pos_p.le) (inv_le_one_of_one_le₀ h1d)
        (by omega : 1 ≤ (ℓ + 1) / 2)).trans_eq (pow_one _)
    calc ∫ G, higherOrderSelfConn G.moorePenroseSymmAdj ℓ ∂μ
        ≤ K_self * (d⁻¹ ^ ((ℓ + 1) / 2) + nR⁻¹) := hself_bd
      _ ≤ K_self * (d⁻¹ + d⁻¹) :=
            mul_le_mul_of_nonneg_left (add_le_add hpow_le hnR_inv_le_d_inv) hK_self.le
      _ = 2 * K_self * d⁻¹ := by ring
  let cscale : ℝ := (1 + K_ε * nR⁻¹) * (1 + θ n) ^ ℓ
  have hcscale_ge1 : 1 ≤ cscale := one_le_mul_of_one_le_of_one_le
    (by linarith [mul_nonneg hK_ε.le (inv_nonneg.mpr hnR_pos.le)])
    (one_le_pow₀ (by linarith [hθ_nn n]))
  have hcscale_sub_le : cscale - 1 ≤ K_mult * d⁻¹ := by
    have h1 := one_add_mul_one_add_pow_sub_one_le ℓ
      (mul_nonneg hK_ε.le (inv_nonneg.mpr hnR_pos.le)) hKeps1 (hθ_nn n) hθ1
    have h2 : K_ε * nR⁻¹ + (2 : ℝ) ^ (ℓ + 1) * θ n = K_mult * nR⁻¹ := by
      dsimp [K_mult, θ]; ring
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left hnR_inv_le_d_inv hK_mult_pos.le)
  have hsymm_sbm := expectedSymmNormAdjMatrix_sbm_pow_le (hB n) hBnn hπpos hd_u_pos (yHat n) rfl
    h1' hπemp (hθ_nn n) hdeg_lb hℓ
  let err_up : ℝ := K_off * d⁻¹ / nR
  have herr_up_nn : 0 ≤ err_up := by dsimp [err_up]; positivity
  have hoff_up : ∀ i j : V n, i ≠ j →
      ∫ G, (G.moorePenroseSymmAdj ^ ℓ) i j ∂μ ≤
        cscale * liftBlockMatrix Mblk (yHat n) i j + err_up := fun i j hij ↦ by
    have h1 := hn_off h1d i j hij
    have h12 : (1 + K_ε * nR⁻¹) * (expectedSymmNormAdjMatrix (p n) ^ ℓ) i j ≤
        cscale * liftBlockMatrix Mblk (yHat n) i j := by
      dsimp [cscale]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hsymm_sbm i j)
        (by positivity)
    dsimp [err_up, d, nR] at h1 ⊢; linarith
  let g_up : V n → V n → ℝ := fun i j ↦ cscale * liftBlockMatrix Mblk (yHat n) i j
  have hg_up_nn : ∀ i j : V n, 0 ≤ g_up i j := fun i j ↦
    mul_nonneg (zero_le_one.trans hcscale_ge1) (liftBlockMatrix_nonneg hMblk_nn (yHat n) i j)
  have hg_up_mat : Matrix.of g_up = cscale • liftBlockMatrix Mblk (yHat n) := by
    ext i j; simp [g_up, Matrix.smul_apply, smul_eq_mul]
  have herr_up_mul : nR * err_up = K_off * d⁻¹ := by dsimp [err_up]; field_simp [hnR_ne]
  have hsum_pi :
      (∑ u : κ n, ∑ v : κ n, empClassProp (yHat n) u * Mblk u v * empClassProp (yHat n) v) =
        Target_tau := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hπemp u, hπemp v]
    dsimp [Mblk]
    rw [Matrix.mul_assoc, sbmPiInvSqrtMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hsu : Real.sqrt (π n u) ≠ 0 := (Real.sqrt_pos.mpr (hπpos u)).ne'
    have hsv : Real.sqrt (π n v) ≠ 0 := (Real.sqrt_pos.mpr (hπpos v)).ne'
    field_simp [hsu, hsv]
    rw [Real.sq_sqrt (hπpos u).le, Real.sq_sqrt (hπpos v).le]
  have hhom_eq : (fun G : SimpleGraph (V n) ↦ higherOrderHomophily G.moorePenroseSymmAdj ℓ (y n)) =
      fun G ↦ weightedHomophily (G.moorePenroseSymmAdj ^ ℓ) (y n) := by
    funext G; exact higherOrderHomophily_def _ _ _
  have htot_eq : (fun G : SimpleGraph (V n) ↦ higherOrderTotalConn G.moorePenroseSymmAdj ℓ) =
      fun G ↦ totalConnectivity (G.moorePenroseSymmAdj ^ ℓ) := by
    funext G; exact higherOrderTotalConn_def _ _
  have htrace_eq : ((confusionMatrix (y n) (yHat n))ᵀ * Mblk *
      confusionMatrix (y n) (yHat n)).trace = Target_h := by
    dsimp [Target_h, Mblk]; simp only [Matrix.mul_assoc]
  have hK_up_le : K_up * d⁻¹ ≤ K * d⁻¹ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hd_pos_p.le)
  have h_upper_h :
      ∫ G, higherOrderHomophily G.moorePenroseSymmAdj ℓ (y n) ∂μ - Target_h ≤ K * d⁻¹ := by
    have hbound := offdiag_sum_weighted_le (fun G ↦ G.moorePenroseSymmAdj ^ ℓ)
      μ g_up hg_up_nn err_up herr_up_nn hoff_up (y n)
    have hwh : weightedHomophily (cscale • liftBlockMatrix Mblk (yHat n)) (y n) =
        cscale * weightedHomophily (liftBlockMatrix Mblk (yHat n)) (y n) := by
      simp_rw [weightedHomophily_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      ring
    rw [hg_up_mat, hwh, weightedHomophily_liftBlockMatrix_eq_trace Mblk (y n) (yHat n),
      htrace_eq, hself_eq, herr_up_mul] at hbound
    have hmul_c : (cscale - 1) * Target_h ≤ K_mult * d⁻¹ :=
      ((mul_le_mul_of_nonneg_left hTh_le1 (sub_nonneg.mpr hcscale_ge1)).trans_eq
        (mul_one _)).trans hcscale_sub_le
    rw [hhom_eq]; dsimp [K_up] at hK_up_le; linarith
  have h_upper_tau :
      ∫ G, higherOrderTotalConn G.moorePenroseSymmAdj ℓ ∂μ - Target_tau ≤ K * d⁻¹ := by
    have hbound := offdiag_sum_total_le (fun G ↦ G.moorePenroseSymmAdj ^ ℓ)
      μ g_up hg_up_nn err_up herr_up_nn hoff_up
    have htc : totalConnectivity (cscale • liftBlockMatrix Mblk (yHat n)) =
        cscale * totalConnectivity (liftBlockMatrix Mblk (yHat n)) := by
      simp_rw [totalConnectivity_def, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
    rw [hg_up_mat, htc, totalConnectivity_liftBlockMatrix_eq Mblk (yHat n), hsum_pi,
      hself_eq, herr_up_mul] at hbound
    have hmul_c : (cscale - 1) * Target_tau ≤ K_mult * d⁻¹ :=
      ((mul_le_mul_of_nonneg_left hTtau_le1 (sub_nonneg.mpr hcscale_ge1)).trans_eq
        (mul_one _)).trans hcscale_sub_le
    rw [htot_eq]; dsimp [K_up] at hK_up_le; linarith
  have hEh_nn : 0 ≤ ∫ G, higherOrderHomophily G.moorePenroseSymmAdj ℓ (y n) ∂μ :=
    integral_nonneg fun G ↦ by
      rw [higherOrderHomophily_def, weightedHomophily_def]
      exact mul_nonneg (inv_nonneg.mpr hnR_pos.le)
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (G.pow_moorePenroseSymmAdj_nonneg ℓ i j) (kroneckerDelta_nonneg _ _))
  have hEtau_nn : 0 ≤ ∫ G, higherOrderTotalConn G.moorePenroseSymmAdj ℓ ∂μ :=
    integral_nonneg fun G ↦ by
      rw [higherOrderTotalConn_def, totalConnectivity_def]
      exact mul_nonneg (inv_nonneg.mpr hnR_pos.le)
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          G.pow_moorePenroseSymmAdj_nonneg ℓ i j)
  have hKb_le_K : K_b ≤ K := by
    have hnn : 0 ≤ (2 * (ℓ : ℝ) + 1) * (C / c₁) ^ ℓ := by positivity
    exact (show K_b ≤ K_lo by dsimp [K_lo]; linarith).trans (le_max_right _ _)
  have h_lower_both :
      Target_h - ∫ G, higherOrderHomophily G.moorePenroseSymmAdj ℓ (y n) ∂μ ≤ K * d⁻¹ ∧
        Target_tau - ∫ G, higherOrderTotalConn G.moorePenroseSymmAdj ℓ ∂μ ≤ K * d⁻¹ := by
    by_cases hKb_ge : 1 ≤ K_b * d⁻¹
    · have hKd : 1 ≤ K * d⁻¹ :=
        hKb_ge.trans (mul_le_mul_of_nonneg_right hKb_le_K (inv_nonneg.mpr hd_pos_p.le))
      exact ⟨by linarith, by linarith⟩
    · push Not at hKb_ge
      let α : ℝ := 1 - K_b * d⁻¹
      have hα0 : 0 ≤ α := by dsimp [α]; linarith
      have hα1 : α ≤ 1 := by dsimp [α]; linarith [mul_nonneg hK_b.le (inv_nonneg.mpr hd_pos_p.le)]
      let diag_bd : ℝ := (C / c₁) ^ ℓ / nR
      let err_lo : ℝ := (2 * (ℓ - 1 : ℕ) : ℝ) * (C / c₁) ^ ℓ / nR ^ 2 + K_b * (d ^ (ℓ - 1) / nR ^ 2)
      have herr_lo_nn : 0 ≤ err_lo := by dsimp [err_lo]; positivity
      obtain ⟨hmat_diag, hmat_off⟩ := sbm_pow_lower_matrix_bound (hB n) hBnn hπpos
        (yHat n) rfl hn_pos h1' hπemp hC hc₁ hdpos hBC (fun u ↦ (hcev u).1) hdeg_p_pos hℓ
      let g_blk : V n → V n → ℝ := fun i j ↦ liftBlockMatrix Mblk (yHat n) i j
      have hg_blk_nn : ∀ i j : V n, 0 ≤ g_blk i j := fun i j ↦
        liftBlockMatrix_nonneg hMblk_nn (yHat n) i j
      have hg_blk_mat : Matrix.of g_blk = liftBlockMatrix Mblk (yHat n) := by ext i j; simp [g_blk]
      have hoff_lo : ∀ i j : V n, i ≠ j →
          α * g_blk i j - err_lo ≤ ∫ G, (G.moorePenroseSymmAdj ^ ℓ) i j ∂μ := fun i j hij ↦ by
        have h_set_le := setIntegral_le_integral (μ := μ)
          (s := {G : SimpleGraph (V n) | G.edist i j = (ℓ : ℕ∞)}) Integrable.of_finite
          (Eventually.of_forall fun G ↦ G.pow_moorePenroseSymmAdj_nonneg ℓ i j)
        have h_bd := (hn_bd_ge h1d i j hij).trans h_set_le
        have h_mul := mul_le_mul_of_nonneg_left (hmat_off i j hij) hα0
        have h_coef :
            α * ((2 * (ℓ - 1 : ℕ) : ℝ) * (C / c₁) ^ ℓ / nR ^ 2) ≤
              (2 * (ℓ - 1 : ℕ) : ℝ) * (C / c₁) ^ ℓ / nR ^ 2 :=
          mul_le_of_le_one_left (by positivity) hα1
        dsimp [g_blk, err_lo, α, d, nR] at h_mul h_bd h_coef ⊢; linarith
      have herr_tot_le : diag_bd + nR * err_lo ≤
          ((2 * (ℓ : ℝ) + 1) * (C / c₁) ^ ℓ + K_b) * d⁻¹ := by
        have hrew : diag_bd + nR * err_lo = (C / c₁) ^ ℓ * nR⁻¹ +
            (2 * (ℓ - 1 : ℕ) : ℝ) * (C / c₁) ^ ℓ * nR⁻¹ + K_b * (d ^ (ℓ - 1) / nR) := by
          dsimp [diag_bd, err_lo]; field_simp [hnR_ne]; ring
        have hl_le : (2 * (ℓ - 1 : ℕ) : ℝ) ≤ 2 * (ℓ : ℝ) := by
          have : ((ℓ - 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Nat.sub_le ℓ 1
          linarith
        have h1 : (C / c₁) ^ ℓ * nR⁻¹ ≤ (C / c₁) ^ ℓ * d⁻¹ :=
          mul_le_mul_of_nonneg_left hnR_inv_le_d_inv (by positivity)
        have h2 : (2 * (ℓ - 1 : ℕ) : ℝ) * (C / c₁) ^ ℓ * nR⁻¹ ≤
            (2 * (ℓ : ℝ) * (C / c₁) ^ ℓ) * d⁻¹ :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl_le (by positivity))
            (inv_nonneg.mpr hnR_pos.le)).trans
            (mul_le_mul_of_nonneg_left hnR_inv_le_d_inv (by positivity))
        have h3 : K_b * (d ^ (ℓ - 1) / nR) ≤ K_b * d⁻¹ :=
          mul_le_mul_of_nonneg_left hd_pow_div_nR_le hK_b.le
        rw [hrew]; linarith
      have hK_lo_le : K_lo * d⁻¹ ≤ K * d⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hd_pos_p.le)
      constructor
      · have hbound := offdiag_sum_weighted_ge (fun G ↦ G.moorePenroseSymmAdj ^ ℓ)
          (fun G i j ↦ G.pow_moorePenroseSymmAdj_nonneg ℓ i j) μ g_blk hg_blk_nn
          hα1 herr_lo_nn hmat_diag hoff_lo (y n)
        rw [hg_blk_mat, weightedHomophily_liftBlockMatrix_eq_trace Mblk (y n) (yHat n),
          htrace_eq, ← hhom_eq] at hbound
        have hmul_k : K_b * d⁻¹ * Target_h ≤ K_b * d⁻¹ :=
          mul_le_of_le_one_right (by positivity) hTh_le1
        dsimp [α, nR, K_lo] at hbound hK_lo_le ⊢; linarith
      · have hbound := offdiag_sum_total_ge (fun G ↦ G.moorePenroseSymmAdj ^ ℓ)
          (fun G i j ↦ G.pow_moorePenroseSymmAdj_nonneg ℓ i j) μ g_blk hg_blk_nn
          hα1 herr_lo_nn hmat_diag hoff_lo
        rw [hg_blk_mat, totalConnectivity_liftBlockMatrix_eq Mblk (yHat n), hsum_pi,
          ← htot_eq] at hbound
        have hmul_k : K_b * d⁻¹ * Target_tau ≤ K_b * d⁻¹ :=
          mul_le_of_le_one_right (by positivity) hTtau_le1
        dsimp [α, nR, K_lo] at hbound hK_lo_le ⊢; linarith
  exact ⟨abs_le.mpr ⟨by linarith [h_lower_both.1], by linarith [h_upper_h]⟩,
    abs_le.mpr ⟨by linarith [h_lower_both.2], by linarith [h_upper_tau]⟩, hself_bd⟩

/-- Finite counterexample refuting the `Bhat ^ (2 * ℓ)` exponent in
`eq:expected_l_homophily_approx` (`main.tex:659`) at `k = 2`, `h = 0`, `ℓ = 1`, `π = ![1/2, 1/2]`:
`Tr(Π¹/² Bhat Π¹/²) = 0 ≠ 1 = Tr(Π¹/² Bhat^2 Π¹/²)`. -/
theorem eq_expected_l_homophily_approx_two_ell_counterexample :
    let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := plantedPartitionB 2 10 0
    let Bhat := normalizedBlockMatrix B π
    (sbmPiSqrtMat π * Bhat ^ 1 * sbmPiSqrtMat π).trace = 0 ∧
      (sbmPiSqrtMat π * Bhat ^ (2 * 1) * sbmPiSqrtMat π).trace = 1 := by
  dsimp only
  set π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set B : Matrix (Fin 2) (Fin 2) ℝ := plantedPartitionB 2 10 0
  set Bhat := normalizedBlockMatrix B π
  have hB : B = Matrix.of ![![0, 20], ![20, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, plantedPartitionB_apply_eq,
      plantedPartitionB_apply_ne] <;> norm_num
  have hd : ∀ u : Fin 2, sbmDegreeVec B π u = 10 := fun u ↦ by
    fin_cases u <;> norm_num [sbmDegreeVec_apply, Fin.sum_univ_two, hB, π]
  have hs : ∀ a : ℝ, 0 ≤ a → (Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ = a⁻¹ := fun a ha ↦ by
    rw [← mul_inv, Real.mul_self_sqrt ha]
  have hBhat : Bhat = Matrix.of ![![0, 1], ![1, 0]] := by
    ext u v; fin_cases u <;> fin_cases v <;>
      first
      | (simp [Bhat, normalizedBlockMatrix_apply, hB]; done)
      | (dsimp only [Bhat]; rw [normalizedBlockMatrix_apply, hd, hd]
         simp only [Matrix.of_apply, hB, π]; norm_num
         rw [show (Real.sqrt 10)⁻¹ * (Real.sqrt 2)⁻¹ * 20 * (Real.sqrt 2)⁻¹ * (Real.sqrt 10)⁻¹ =
           ((Real.sqrt 10)⁻¹ * (Real.sqrt 10)⁻¹) * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * 20 by
           ring, hs 10 (by norm_num), hs 2 (by norm_num)]
         norm_num)
  have hBhat2 : Bhat ^ 2 = 1 := by
    ext i j; rw [sq, hBhat]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · rw [pow_one, hBhat, Matrix.trace]
    simp [Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]
  · rw [mul_one, hBhat2, Matrix.mul_one, Matrix.trace]
    simp only [Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, sbmPiSqrtMat_def,
      Matrix.diagonal_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, π, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_div]
    norm_num
    rw [hs 2 (by norm_num)]
    norm_num

/-- Finite witness on the complete graph `K_{d+1}` (`d ≥ 1`) showing that
`higherOrderSelfConn G.moorePenroseSymmAdj 2 = 1 / d`, proving that self-connectivity at `ℓ = 2`
scales as `Θ(1 / ⟨d⟩)` rather than `O(1 / ⟨d⟩²)` (`main.tex:660, 1326, 1989–1993, 2016`). -/
theorem completeGraph_selfConn_two {d : ℕ} (hd : 1 ≤ d) :
    higherOrderSelfConn ((⊤ : SimpleGraph (Fin (d + 1))).moorePenroseSymmAdj) 2 =
      (d : ℝ)⁻¹ := by
  let G : SimpleGraph (Fin (d + 1)) := ⊤
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hdeg : ∀ u : Fin (d + 1), G.degree u = d := fun u ↦ by
    have hnf : G.neighborFinset u = Finset.univ.erase u := by
      ext v; simp [G, Finset.mem_erase, ne_comm]
    rw [← G.card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hmp : ∀ u v : Fin (d + 1), G.moorePenroseSymmAdj u v =
      if u = v then 0 else (d : ℝ)⁻¹ := fun u v ↦ by
    rw [SimpleGraph.moorePenroseSymmAdj_apply]
    by_cases huv : u = v
    · subst huv
      have hnl : ¬ G.Adj u u := G.loopless.irrefl u
      simp only [hnl, ↓reduceIte]
    · have hadj : G.Adj u v := huv
      simp only [hadj, ↓reduceIte, huv]
      rw [hdeg u, hdeg v, Real.sqrt_mul (Nat.cast_nonneg d),
        Real.mul_self_sqrt (Nat.cast_nonneg d)]
  have hdiag : ∀ i : Fin (d + 1), (G.moorePenroseSymmAdj ^ 2) i i = (d : ℝ)⁻¹ := fun i ↦ by
    rw [sq, Matrix.mul_apply]
    have hsum : ∑ k : Fin (d + 1), G.moorePenroseSymmAdj i k * G.moorePenroseSymmAdj k i =
        ∑ k ∈ Finset.univ.erase i, ((d : ℝ)⁻¹ * (d : ℝ)⁻¹) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hmp i i,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_mul, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      rw [hmp i k, hmp k i, ite_eq_right_iff.mpr (fun h ↦ absurd h hki.symm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hki)]
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hd0]
  rw [higherOrderSelfConn_def, selfConnectivity_def]
  change (↑(Fintype.card (Fin (d + 1))) : ℝ)⁻¹ *
      ∑ i : Fin (d + 1), (G.moorePenroseSymmAdj ^ 2) i i = (d : ℝ)⁻¹
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

end SbmHigherOrderHomophily

end Papers.arxiv_2508_17822
