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
import Papers.arxiv_2508_17822.SbmBounds
import Papers.arxiv_2508_17822.SbmFirstOrder

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.WalkExpectation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.WalkPatternBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Second-Order SBM Homophily Bound (`lemma:sbm_homophily`, `r = 2`)

Formalizes the second-order (`r = 2`) bound and matrix discrepancy witness of
`lemma:sbm_homophily` (`main.tex:1338`, proof `L1856–1943`) from Rubin, Loomba, and Jones,
*Limits of message passing for node classification: How class-bottlenecks restrict signal-to-noise
ratio* (`arXiv:2508.17822v1`), proved unconditionally under standard Lean axioms:

1. **Second-order bound (`sbm_homophily_order_two_le`)**:
   - Combines `expect_pow_moorePenroseSymmAdj_two_diag_le` (`eq:expect_adj2_lambda0`), the
     direct `O(⟨d_n⟩ / |V n|)` sub-boundary `t = 1` bound (via
     `SimpleGraph.integral_walk_prod_on_edgeEvent_le` and
     `SimpleGraph.exists_integral_inv_add_one_pow_poissonMeasure_mul_le`, absorbed into `ε₀ n`),
     and the boundary `t = 2` damped bound (`setIntegral_pow_moorePenroseSymmAdj_boundary_le`
     + antitonicity of `x ↦ (1 - exp (-x)) / x` showing `damped(d') ≤ (1 + 2 θ) damped(d)`)
     to bound `E[higherOrderHomophily G.moorePenroseSymmAdj 2 (y n)]` by
     `(1 + ε₀ n) (1 + θ n)² (π_nᵀ D_n⁻¹ B_n D_n⁻¹ π_n) + (1 + ε₂ n) (1 + 2 θ n) (1 + θ n)
     Tr(C_nᵀ D_n⁻¹/² B_n diag(sbmDampedDiagVec) Π_n B_n D_n⁻¹/² C_n)`.
2. **Discrepancy witness (`sbm_homophily_two_d_matrix_counterexample`)**:
   - Finite `2`-class witness showing that the printed second term
     `Tr(Cᵀ D⁻¹ B {D⁻¹ - D⁻²(I - e⁻ᴰ)} Π B M)` (`main.tex:1338, 1934, 1940`) without symmetric
     `D⁻¹/² ... D⁻¹/²` disagrees with the proof's summation `(D_{uu} D_{vv})⁻¹/² ... C_{wu} C_{wv}`.

## Source correspondence

`main.tex`:
- `lemma:sbm_homophily` (`L1333–1342`), proof (`L1856–1943`), `eq:expect_adj2` (`L1859`),
  `eq:expect_adj2_lambda0` (`L1865`), `eq:expect_adj2_lambda1` (`L1873`),
  `eq:expect_adj2_lambda2` (`L1879`), `eq:expect_adj2_final` (`L1884`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for repairs to `lemma:sbm_homophily` (`D⁻¹/² ... D⁻¹/² C`
rather than `D⁻¹ ... I`/`M` in `main.tex:1338, 1934, 1940`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators NNReal Topology unitInterval

namespace Papers.arxiv_2508_17822

section Helpers

private lemma sbm_damped_blk_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) (u v : κ) :
    (sbmDegInvSqrtMat B π * B * Matrix.diagonal (sbmDampedDiagVec B π) * sbmPiMat π * B *
        sbmDegInvSqrtMat B π) u v =
      (Real.sqrt (sbmDegreeVec B π u))⁻¹ *
        (∑ w : κ, B u w * sbmDampedDiagVec B π w * π w * B w v) *
        (Real.sqrt (sbmDegreeVec B π v))⁻¹ := by
  have hL :
      ((sbmDegInvSqrtMat B π * B * Matrix.diagonal (sbmDampedDiagVec B π) * sbmPiMat π * B) *
          sbmDegInvSqrtMat B π) u v =
        (sbmDegInvSqrtMat B π * (B * Matrix.diagonal (sbmDampedDiagVec B π) * sbmPiMat π * B))
            u v *
          (Real.sqrt (sbmDegreeVec B π v))⁻¹ := by
    rw [sbmDegInvSqrtMat_def, Matrix.mul_diagonal]
    simp only [Matrix.mul_assoc]
  rw [hL, sbmDegInvSqrtMat_def, Matrix.diagonal_mul]
  congr 1; congr 1
  have hassoc :
      B * Matrix.diagonal (sbmDampedDiagVec B π) * sbmPiMat π * B =
        (B * (Matrix.diagonal (sbmDampedDiagVec B π) * sbmPiMat π)) * B := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single w
    (fun k _ hk ↦ by
      rw [sbmPiMat_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hk, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ w) h), sbmPiMat_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq]
  ring

private lemma sbm_inv_sqrt_le {d d' θ : ℝ} (hd : 0 < d) (hd' : 0 < d')
    (hle : d ≤ (1 + θ) * d') (h1θ : 0 ≤ 1 + θ) :
    (Real.sqrt d')⁻¹ ≤ Real.sqrt (1 + θ) * (Real.sqrt d)⁻¹ := by
  have hs := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_mul h1θ, ← one_le_div (Real.sqrt_pos.mpr hd)] at hs
  rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hd')]
  exact hs.trans_eq (by ring)

private lemma sbm_diag_quad_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) :
    π ⬝ᵥ (sbmDegInvMat B π *ᵥ (B *ᵥ (sbmDegInvMat B π *ᵥ π))) =
      ∑ u : κ, ∑ v : κ,
        π u * ((sbmDegreeVec B π u)⁻¹ * B u v * (sbmDegreeVec B π v)⁻¹) * π v := by
  simp only [dotProduct, Matrix.mulVec, sbmDegInvMat_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single u
    (fun a _ ha ↦ by rw [Matrix.diagonal_apply_ne _ ha.symm, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ u) h), Matrix.diagonal_apply_eq, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_eq_single v
    (fun b _ hb ↦ by rw [Matrix.diagonal_apply_ne _ hb.symm, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ v) h), Matrix.diagonal_apply_eq]
  ring

private lemma sbm_order_two_diag_tot {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    [DecidableEq κ] {p : Sym2 V → unitInterval} {B : Matrix κ κ ℝ} {π : κ → ℝ} {yHat : V → κ}
    (hBnn : ∀ u v : κ, 0 ≤ B u v)
    (hd_u_pos : ∀ u : κ, 0 < sbmDegreeVec B π u)
    (hπemp : ∀ u : κ, empClassProp yHat u = π u)
    {ε₀ θ : ℝ} (h1ε₀ : 0 ≤ 1 + ε₀) (h1θ : 0 ≤ 1 + θ)
    (hdiag_vec : ∀ i : V,
      (expectedDegreeVec p i)⁻¹ ≤ (1 + θ) * (sbmDegreeVec B π (yHat i))⁻¹)
    (hA_eq : ∀ {i j : V}, i ≠ j →
      expectedAdjMatrix p i j = (Fintype.card V : ℝ)⁻¹ * B (yHat i) (yHat j))
    (hn_diag : ∀ i : V,
      ∫ G, (G.moorePenroseSymmAdj ^ 2) i i ∂(inhomogeneousRandomMeasure V p) ≤
        (1 + ε₀) * ∑ j ∈ Finset.univ.erase i,
          (expectedDegreeVec p i)⁻¹ * (expectedDegreeVec p j)⁻¹ * expectedAdjMatrix p i j) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V,
        ∫ G, (G.moorePenroseSymmAdj ^ 2) i i ∂(inhomogeneousRandomMeasure V p) ≤
      (1 + ε₀) * (1 + θ) ^ 2 *
        (π ⬝ᵥ (sbmDegInvMat B π *ᵥ (B *ᵥ (sbmDegInvMat B π *ᵥ π)))) := by
  have hterm_i : ∀ i : V,
      ∫ G, (G.moorePenroseSymmAdj ^ 2) i i ∂(inhomogeneousRandomMeasure V p) ≤
        (1 + ε₀) * (1 + θ) ^ 2 *
          (∑ j : V, (sbmDegreeVec B π (yHat i))⁻¹ * (sbmDegreeVec B π (yHat j))⁻¹ *
            ((Fintype.card V : ℝ)⁻¹ * B (yHat i) (yHat j))) := fun i ↦ by
    have hsum_j :
        ∑ j ∈ Finset.univ.erase i,
            (expectedDegreeVec p i)⁻¹ * (expectedDegreeVec p j)⁻¹ * expectedAdjMatrix p i j ≤
          (1 + θ) ^ 2 * ∑ j : V,
            (sbmDegreeVec B π (yHat i))⁻¹ * (sbmDegreeVec B π (yHat j))⁻¹ *
              ((Fintype.card V : ℝ)⁻¹ * B (yHat i) (yHat j)) := by
      have hsub :
          ∑ j ∈ Finset.univ.erase i,
              (expectedDegreeVec p i)⁻¹ * (expectedDegreeVec p j)⁻¹ * expectedAdjMatrix p i j ≤
            ∑ j ∈ Finset.univ.erase i, (1 + θ) ^ 2 *
              ((sbmDegreeVec B π (yHat i))⁻¹ * (sbmDegreeVec B π (yHat j))⁻¹ *
                ((Fintype.card V : ℝ)⁻¹ * B (yHat i) (yHat j))) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        rw [hA_eq hij]
        have hA_nn : 0 ≤ (Fintype.card V : ℝ)⁻¹ * B (yHat i) (yHat j) :=
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hBnn _ _)
        have hmul := mul_le_mul (hdiag_vec i) (hdiag_vec j)
          (inv_nonneg.mpr (expectedDegreeVec_nonneg p j))
          (mul_nonneg h1θ (inv_nonneg.mpr (hd_u_pos _).le))
        exact (mul_le_mul_of_nonneg_right hmul hA_nn).trans_eq (by ring)
      rw [← Finset.mul_sum] at hsub
      refine hsub.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun j ↦ ?_)
        (sq_nonneg _))
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hd_u_pos _).le)
        (inv_nonneg.mpr (hd_u_pos _).le))
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hBnn _ _))
    exact (hn_diag i).trans ((mul_le_mul_of_nonneg_left hsum_j h1ε₀).trans_eq (by ring))
  have havg : ∑ i : V, ∫ G, (G.moorePenroseSymmAdj ^ 2) i i ∂(inhomogeneousRandomMeasure V p) ≤
      (1 + ε₀) * (1 + θ) ^ 2 * ∑ i : V, ∑ j : V,
        (sbmDegreeVec B π (yHat i))⁻¹ * (sbmDegreeVec B π (yHat j))⁻¹ *
          ((Fintype.card V : ℝ)⁻¹ * B (yHat i) (yHat j)) :=
    (Finset.sum_le_sum fun i _ ↦ hterm_i i).trans_eq (Finset.mul_sum _ _ _).symm
  have hsum_i :
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V,
          ∫ G, (G.moorePenroseSymmAdj ^ 2) i i ∂(inhomogeneousRandomMeasure V p) ≤
        (1 + ε₀) * (1 + θ) ^ 2 *
          ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V,
            (sbmDegreeVec B π (yHat i))⁻¹ * (sbmDegreeVec B π (yHat j))⁻¹ *
              ((Fintype.card V : ℝ)⁻¹ * B (yHat i) (yHat j))) :=
    (mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by ring)
  let Mdiag : Matrix κ κ ℝ := sbmDegInvMat B π * B * sbmDegInvMat B π
  have htc :
      totalConnectivity (liftBlockMatrix Mdiag yHat) =
        (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V,
          (sbmDegreeVec B π (yHat i))⁻¹ * (sbmDegreeVec B π (yHat j))⁻¹ *
            ((Fintype.card V : ℝ)⁻¹ * B (yHat i) (yHat j)) := by
    rw [totalConnectivity_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [liftBlockMatrix_apply]
    dsimp [Mdiag]
    rw [Matrix.mul_assoc, sbmDegInvMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hdiag_quad :
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V,
          (sbmDegreeVec B π (yHat i))⁻¹ * (sbmDegreeVec B π (yHat j))⁻¹ *
            ((Fintype.card V : ℝ)⁻¹ * B (yHat i) (yHat j)) =
        π ⬝ᵥ (sbmDegInvMat B π *ᵥ (B *ᵥ (sbmDegInvMat B π *ᵥ π))) := by
    rw [← htc, totalConnectivity_liftBlockMatrix_eq, sbm_diag_quad_apply]
    simp_rw [hπemp]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp [Mdiag]
    rw [Matrix.mul_assoc, sbmDegInvMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  rwa [hdiag_quad] at hsum_i


private lemma sbm_order_two_damped_le {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] {p : Sym2 V → unitInterval}
    {B : Matrix κ κ ℝ} (π : κ → ℝ) (yHat : V → κ)
    (hBnn : ∀ u v : κ, 0 ≤ B u v)
    (h0' : ∀ u v : κ, 0 ≤ B u v / (Fintype.card V : ℝ))
    (hπemp : ∀ u : κ, empClassProp yHat u = π u)
    (hd_u_pos : ∀ u : κ, 0 < sbmDegreeVec B π u)
    {θ : ℝ} (hθ_nn : 0 ≤ θ)
    (hdeg_eq : ∀ i : V, expectedDegreeVec p i =
      sbmDegreeVec B π (yHat i) - B (yHat i) (yHat i) / (Fintype.card V : ℝ))
    (hdeg_lb : ∀ u : κ, 0 < sbmDegreeVec B π u - B u u / (Fintype.card V : ℝ) ∧
      sbmDegreeVec B π u ≤ (1 + θ) * (sbmDegreeVec B π u - B u u / (Fintype.card V : ℝ)))
    (hA_le : ∀ a b : V, expectedAdjMatrix p a b ≤ sbmBlockExpectedAdj B yHat a b)
    (i j : V) :
    let Mblk : Matrix κ κ ℝ := sbmDegInvSqrtMat B π * B *
      Matrix.diagonal (sbmDampedDiagVec B π) * sbmPiMat π * B * sbmDegInvSqrtMat B π
    (expectedInvSqrtDegMatrix p * expectedAdjMatrix p *
        (dampedInvDegMatrix p * expectedAdjMatrix p) ^ 1 * expectedInvSqrtDegMatrix p) i j ≤
      (1 + 2 * θ) * (1 + θ) * liftBlockMatrix Mblk yHat i j := by
  intro Mblk
  rw [expectedAdj_mul_damped_mul_expectedAdj_apply, liftBlockMatrix_apply]
  have hi_sub : (Real.sqrt (expectedDegreeVec p i))⁻¹ ≤
      Real.sqrt (1 + θ) * (Real.sqrt (sbmDegreeVec B π (yHat i)))⁻¹ := by
    rw [hdeg_eq i]
    exact sbm_inv_sqrt_le (hd_u_pos _) (hdeg_lb (yHat i)).1 (hdeg_lb (yHat i)).2 (by linarith)
  have hj_sub : (Real.sqrt (expectedDegreeVec p j))⁻¹ ≤
      Real.sqrt (1 + θ) * (Real.sqrt (sbmDegreeVec B π (yHat j)))⁻¹ := by
    rw [hdeg_eq j]
    exact sbm_inv_sqrt_le (hd_u_pos _) (hdeg_lb (yHat j)).1 (hdeg_lb (yHat j)).2 (by linarith)
  have hl_dam : ∀ l : V,
      dampedInvDegMatrix p l l ≤ (1 + 2 * θ) * sbmDampedDiagVec B π (yHat l) := fun l ↦ by
    rw [dampedInvDegMatrix_apply_self, sbmDampedDiagVec_def, hdeg_eq l]
    refine damped_diag_le_one_add_two_mul (hd_u_pos (yHat l)) hθ_nn (hdeg_lb (yHat l)).1 ?_
      (hdeg_lb (yHat l)).2
    have hdiag_nn : 0 ≤ B (yHat l) (yHat l) / (Fintype.card V : ℝ) := h0' _ _
    linarith
  have hsum_l :
      ∑ l : V, expectedAdjMatrix p i l * dampedInvDegMatrix p l l * expectedAdjMatrix p l j ≤
        (1 + 2 * θ) * ((Fintype.card V : ℝ)⁻¹ *
          ∑ w : κ, B (yHat i) w * sbmDampedDiagVec B π w * π w * B w (yHat j)) := by
    have hterm_l : ∀ l : V,
        expectedAdjMatrix p i l * dampedInvDegMatrix p l l * expectedAdjMatrix p l j ≤
          (1 + 2 * θ) *
            (sbmBlockExpectedAdj B yHat i l * sbmDampedDiagVec B π (yHat l) *
              sbmBlockExpectedAdj B yHat l j) := fun l ↦ by
      have ha := hA_le i l
      have hb := hA_le l j
      have hc := hl_dam l
      have hblk_nn : ∀ a b : V, 0 ≤ sbmBlockExpectedAdj B yHat a b := fun a b ↦ by
        rw [sbmBlockExpectedAdj_apply]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hBnn _ _)
      have h1 := mul_le_mul ha hc (dampedInvDegMatrix_diag_nonneg p l) (hblk_nn i l)
      have h1_nn : 0 ≤ (1 + 2 * θ) *
          (sbmBlockExpectedAdj B yHat i l * sbmDampedDiagVec B π (yHat l)) :=
        mul_nonneg (by linarith) (mul_nonneg (hblk_nn i l)
          (sbmDampedDiagVec_nonneg B π (yHat l) (hd_u_pos _).le))
      have h1' : expectedAdjMatrix p i l * dampedInvDegMatrix p l l ≤
          (1 + 2 * θ) * (sbmBlockExpectedAdj B yHat i l * sbmDampedDiagVec B π (yHat l)) :=
        h1.trans_eq (by ring)
      have h2 := mul_le_mul h1' hb (expectedAdjMatrix_nonneg p l j) h1_nn
      refine h2.trans_eq ?_; ring
    have hsum1 :
        ∑ l : V, expectedAdjMatrix p i l * dampedInvDegMatrix p l l * expectedAdjMatrix p l j ≤
          ∑ l : V, (1 + 2 * θ) *
            (sbmBlockExpectedAdj B yHat i l * sbmDampedDiagVec B π (yHat l) *
              sbmBlockExpectedAdj B yHat l j) :=
      Finset.sum_le_sum fun l _ ↦ hterm_l l
    rw [← Finset.mul_sum] at hsum1
    refine hsum1.trans_eq ?_
    congr 1
    have hblk_mul :
        (sbmBlockExpectedAdj B yHat * liftClassDiag (fun w ↦ sbmDampedDiagVec B π w) yHat *
            sbmBlockExpectedAdj B yHat) i j =
          (Fintype.card V : ℝ)⁻¹ *
            ∑ w : κ, B (yHat i) w * sbmDampedDiagVec B π w * π w * B w (yHat j) := by
      rw [sbmBlockExpectedAdj_def, liftBlockMatrix_mul_liftClassDiag,
        liftBlockMatrix_mul_liftBlockMatrix _ _ π yHat hπemp, liftBlockMatrix_apply]
      congr 1
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single w
        (fun a _ ha ↦ by rw [sbmPiMat_apply_of_ne π ha, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ w) h), sbmPiMat_apply_self, Matrix.mul_diagonal]
    rw [← hblk_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single l
      (fun k _ hk ↦ by rw [liftClassDiag_apply_of_ne _ yHat hk, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ l) h), liftClassDiag_apply_self]
  have hsum_nn : 0 ≤ ∑ l : V, expectedAdjMatrix p i l * dampedInvDegMatrix p l l *
      expectedAdjMatrix p l j :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg (expectedAdjMatrix_nonneg _ _ _)
      (dampedInvDegMatrix_diag_nonneg _ _)) (expectedAdjMatrix_nonneg _ _ _)
  have h123 := mul_le_mul (mul_le_mul_of_nonneg_right hi_sub hsum_nn) hj_sub (by positivity)
    (by positivity)
  have h_mid := h123.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum_l (by positivity)) (by positivity))
  refine h_mid.trans_eq ?_
  dsimp only [Mblk]
  rw [sbm_damped_blk_apply B π]
  have hsq : Real.sqrt (1 + θ) * Real.sqrt (1 + θ) = 1 + θ :=
    Real.mul_self_sqrt (by linarith)
  calc
    Real.sqrt (1 + θ) * (Real.sqrt (sbmDegreeVec B π (yHat i)))⁻¹ *
        ((1 + 2 * θ) * ((Fintype.card V : ℝ)⁻¹ *
          ∑ w : κ, B (yHat i) w * sbmDampedDiagVec B π w * π w * B w (yHat j))) *
        (Real.sqrt (1 + θ) * (Real.sqrt (sbmDegreeVec B π (yHat j)))⁻¹)
        = (1 + 2 * θ) * (Real.sqrt (1 + θ) * Real.sqrt (1 + θ)) *
            ((Fintype.card V : ℝ)⁻¹ *
              ((Real.sqrt (sbmDegreeVec B π (yHat i)))⁻¹ *
                (∑ w : κ, B (yHat i) w * sbmDampedDiagVec B π w * π w * B w (yHat j)) *
                (Real.sqrt (sbmDegreeVec B π (yHat j)))⁻¹)) := by ring
    _ = (1 + 2 * θ) * (1 + θ) * ((Fintype.card V : ℝ)⁻¹ *
            ((Real.sqrt (sbmDegreeVec B π (yHat i)))⁻¹ *
              (∑ w : κ, B (yHat i) w * sbmDampedDiagVec B π w * π w * B w (yHat j)) *
              (Real.sqrt (sbmDegreeVec B π (yHat j)))⁻¹)) := by rw [hsq]

private lemma sbm_order_two_subboundary_term_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {C' c₁' d Kp₁ Kp₂ : ℝ}
    (hC' : 0 < C') (hc₁' : 0 < c₁') (hd : 0 < d) (hKp₁ : 0 < Kp₁) (hKp₂ : 0 < Kp₂)
    (hn_pos : 0 < Fintype.card V)
    (hPois1 : ∀ lam : ℝ≥0, 0 < lam →
      ∫ m : ℕ, (((m : ℝ) + 1) ^ 1)⁻¹ ∂(poissonMeasure lam) ≤ Kp₁ * (lam : ℝ)⁻¹ ^ 1)
    (hPois2 : ∀ lam : ℝ≥0, 0 < lam →
      ∫ m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹ ∂(poissonMeasure lam) ≤ Kp₂ * (lam : ℝ)⁻¹ ^ 2)
    (hA : ∀ u v : V, expectedAdjMatrix p u v ≤ C' * d / (Fintype.card V : ℝ))
    (hdeg_U : ∀ U : Finset V, U.card ≤ 3 → ∀ u ∈ U, (c₁' / 2) * d ≤ extExpectedDeg p U u)
    {i l j : V} (hil : i ≠ l) (hlj : l ≠ j) (hij : i ≠ j) :
    ∫ G in {G : SimpleGraph V | G.edist i j = ((1 : ℕ) : ℕ∞)},
        G.moorePenroseSymmAdj i l * G.moorePenroseSymmAdj l j
        ∂(inhomogeneousRandomMeasure V p) ≤
      (C' ^ 3 * (Kp₁ * Real.sqrt Kp₂) * (c₁' / 2)⁻¹ ^ 2) *
        (d / (Fintype.card V : ℝ) ^ 3) := by
  classical
  let μ := inhomogeneousRandomMeasure V p
  let v : Fin 3 → V := ![i, l, j]
  let U : Finset V := {i, l, j}
  let B : Finset (Sym2 V) := {s(i, l), s(l, j), s(i, j)}
  let S₁ : Set (SimpleGraph V) := {G : SimpleGraph V | G.edist i j = ((1 : ℕ) : ℕ∞)}
  let E_B : Set (SimpleGraph V) := {G : SimpleGraph V | ∀ e ∈ B, e ∈ G.edgeSet}
  have hprod_v : ∀ G : SimpleGraph V,
      (∏ k : Fin 2, G.moorePenroseSymmAdj (v k.castSucc) (v k.succ)) =
        G.moorePenroseSymmAdj i l * G.moorePenroseSymmAdj l j := fun G ↦ by
    rw [Fin.prod_univ_two]
    rfl
  have hpoint : ∀ G : SimpleGraph V,
      S₁.indicator (fun G' ↦ G'.moorePenroseSymmAdj i l * G'.moorePenroseSymmAdj l j) G ≤
        E_B.indicator
          (fun G' ↦ ∏ k : Fin 2, G'.moorePenroseSymmAdj (v k.castSucc) (v k.succ)) G := by
    intro G
    by_cases hG : G ∈ S₁
    · have hadj_ij : G.Adj i j := SimpleGraph.edist_eq_one_iff_adj.mp (by simpa [S₁] using hG)
      have he_ij : s(i, j) ∈ G.edgeSet := (SimpleGraph.mem_edgeSet (G := G)).mpr hadj_ij
      by_cases hGB : G ∈ E_B
      · rw [Set.indicator_of_mem hG, Set.indicator_of_mem hGB, hprod_v]
      · rw [Set.indicator_of_mem hG, Set.indicator_of_notMem hGB]
        have hGB' : ¬ ∀ e ∈ B, e ∈ G.edgeSet := hGB
        push Not at hGB'
        obtain ⟨e, heB, he_not⟩ := hGB'
        have hzero : G.moorePenroseSymmAdj i l * G.moorePenroseSymmAdj l j = 0 := by
          let _ := Classical.decRel G.Adj
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at heB
          rcases heB with rfl | rfl | rfl
          · have hna : ¬ G.Adj i l := by simpa [SimpleGraph.mem_edgeSet] using he_not
            simp [moorePenroseSymmAdj_apply, hna]
          · have hna : ¬ G.Adj l j := by simpa [SimpleGraph.mem_edgeSet] using he_not
            simp [moorePenroseSymmAdj_apply, hna]
          · exact absurd he_ij he_not
        rw [hzero]
    · rw [Set.indicator_of_notMem hG]
      exact Set.indicator_nonneg
        (fun G' _ ↦ Finset.prod_nonneg fun _ _ ↦ G'.moorePenroseSymmAdj_nonneg _ _) G
  have hmono :
      ∫ G in S₁, G.moorePenroseSymmAdj i l * G.moorePenroseSymmAdj l j ∂μ ≤
        ∫ G in E_B, (∏ k : Fin 2, G.moorePenroseSymmAdj (v k.castSucc) (v k.succ)) ∂μ := by
    rw [← integral_indicator (Set.toFinite S₁).measurableSet,
      ← integral_indicator (Set.toFinite E_B).measurableSet]
    exact integral_mono Integrable.of_finite Integrable.of_finite hpoint
  have hU : walkVertexFinset v ⊆ U := by
    intro x hx
    obtain ⟨k, rfl⟩ := (mem_walkVertexFinset_iff v).mp hx
    fin_cases k <;> simp [v, U]
  have hB_sub : walkEdgeFinset v ⊆ B := by
    intro e he
    obtain ⟨k, rfl⟩ := (mem_walkEdgeFinset_iff v).mp he
    fin_cases k <;> simp [v, B]
  have hB_nd : B ⊆ nonDiagSym2Finset V := by
    intro e he
    rw [mem_nonDiagSym2Finset_iff]
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · simpa using hil
    · simpa using hlj
    · simpa using hij
  have hB_in : ∀ e ∈ B, ∀ x ∈ e, x ∈ U := by
    intro e he x hx
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [U]
  have hwalk := SimpleGraph.integral_walk_prod_on_edgeEvent_le p (by norm_num : 1 ≤ 2) v
    hU hB_sub hB_nd hB_in
  have hnot1 : s(i, l) ∉ ({s(l, j), s(i, j)} : Finset (Sym2 V)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at h
    rcases h with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact hil h1
    · exact hij h1
    · exact hlj h2
    · exact hij h1
  have hnot2 : s(l, j) ∉ ({s(i, j)} : Finset (Sym2 V)) := by
    intro h
    simp only [Finset.mem_singleton, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hil h1.symm
    · exact hlj h1
  have hB_prod : ∏ e ∈ B, (p e : ℝ) ≤ (C' * d / (Fintype.card V : ℝ)) ^ 3 := by
    dsimp [B]
    rw [Finset.prod_insert hnot1, Finset.prod_insert hnot2, Finset.prod_singleton]
    have h1 : (p s(i, l) : ℝ) ≤ C' * d / (Fintype.card V : ℝ) := by
      simpa [expectedAdjMatrix_apply, hil] using hA i l
    have h2 : (p s(l, j) : ℝ) ≤ C' * d / (Fintype.card V : ℝ) := by
      simpa [expectedAdjMatrix_apply, hlj] using hA l j
    have h3 : (p s(i, j) : ℝ) ≤ C' * d / (Fintype.card V : ℝ) := by
      simpa [expectedAdjMatrix_apply, hij] using hA i j
    have hmul := mul_le_mul h1
      (mul_le_mul h2 h3 (p s(i, j)).2.1 (div_nonneg (mul_nonneg hC'.le hd.le) (Nat.cast_nonneg _)))
      (mul_nonneg (p s(l, j)).2.1 (p s(i, j)).2.1)
      (div_nonneg (mul_nonneg hC'.le hd.le) (Nat.cast_nonneg _))
    exact hmul.trans_eq (by ring)
  have hV_eq : walkVertexFinset v = U := by
    ext x
    simp only [mem_walkVertexFinset_iff, U, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp [v]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hnot_i : i ∉ ({l, j} : Finset V) := by simp [hil, hij]
  have hnot_l : l ∉ ({j} : Finset V) := by simp [hlj]
  have hinc_i : walkIncidence v i = 1 := by
    rw [walkIncidence_def, Fin.sum_univ_two]
    simp [v, hil.symm, hij.symm]
  have hinc_l : walkIncidence v l = 2 := by
    rw [walkIncidence_def, Fin.sum_univ_two]
    simp [v, hil, hlj.symm]
  have hinc_j : walkIncidence v j = 1 := by
    rw [walkIncidence_def, Fin.sum_univ_two]
    simp [v, hij, hlj]
  let lam0 : ℝ := (c₁' / 2) * d
  have hlam0_pos : 0 < lam0 := by positivity
  have hU_card : U.card ≤ 3 :=
    (Finset.card_insert_le i {l, j}).trans (by
      have hlj_card := Finset.card_insert_le l {j}
      simp only [Finset.card_singleton] at hlj_card
      omega)
  have hdeg_pos_u : ∀ u ∈ U, 0 < (extExpectedDeg p U u).toNNReal ∧
      (extExpectedDeg p U u)⁻¹ ≤ lam0⁻¹ := fun u hu ↦ by
    have hge : lam0 ≤ extExpectedDeg p U u := hdeg_U U hU_card u hu
    have hpos : 0 < extExpectedDeg p U u := hlam0_pos.trans_le hge
    exact ⟨Real.toNNReal_pos.mpr hpos, inv_anti₀ hlam0_pos hge⟩
  have hsqrt_1 : ∀ u ∈ U,
      Real.sqrt (∫ m : ℕ, (((m : ℝ) + 1) ^ 1)⁻¹
          ∂(poissonMeasure (extExpectedDeg p U u).toNNReal)) ≤
        Real.sqrt (Kp₁ * lam0⁻¹) := fun u hu ↦ by
    obtain ⟨hnn, hinv⟩ := hdeg_pos_u u hu
    have hpos : 0 < extExpectedDeg p U u := hlam0_pos.trans_le (hdeg_U U hU_card u hu)
    have hp := hPois1 _ hnn
    rw [Real.coe_toNNReal _ hpos.le, pow_one] at hp
    exact Real.sqrt_le_sqrt (hp.trans (mul_le_mul_of_nonneg_left hinv hKp₁.le))
  have hsqrt_2 : ∀ u ∈ U,
      Real.sqrt (∫ m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹
          ∂(poissonMeasure (extExpectedDeg p U u).toNNReal)) ≤
        Real.sqrt Kp₂ * lam0⁻¹ := fun u hu ↦ by
    obtain ⟨hnn, hinv⟩ := hdeg_pos_u u hu
    have hpos : 0 < extExpectedDeg p U u := hlam0_pos.trans_le (hdeg_U U hU_card u hu)
    have hp := hPois2 _ hnn
    rw [Real.coe_toNNReal _ hpos.le] at hp
    have hle := hp.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv 2) hKp₂.le)
    refine (Real.sqrt_le_sqrt hle).trans_eq ?_
    rw [Real.sqrt_mul hKp₂.le, Real.sqrt_sq (inv_nonneg.mpr hlam0_pos.le)]
  have hi_bd := hsqrt_1 i (by simp [U])
  have hl_bd := hsqrt_2 l (by simp [U])
  have hj_bd := hsqrt_1 j (by simp [U])
  have hpois_prod :
      ∏ u ∈ walkVertexFinset v,
          Real.sqrt (∫ m : ℕ, (((m : ℝ) + 1) ^ walkIncidence v u)⁻¹
            ∂(poissonMeasure (extExpectedDeg p U u).toNNReal)) ≤
        (Kp₁ * Real.sqrt Kp₂) * lam0⁻¹ ^ 2 := by
    rw [hV_eq, Finset.prod_insert hnot_i, Finset.prod_insert hnot_l, Finset.prod_singleton,
      hinc_i, hinc_l, hinc_j]
    have hmul := mul_le_mul hi_bd
      (mul_le_mul hl_bd hj_bd (Real.sqrt_nonneg _) (by positivity))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    refine hmul.trans_eq ?_
    have hsq : Real.sqrt (Kp₁ * lam0⁻¹) * Real.sqrt (Kp₁ * lam0⁻¹) = Kp₁ * lam0⁻¹ :=
      Real.mul_self_sqrt (mul_nonneg hKp₁.le (inv_nonneg.mpr hlam0_pos.le))
    calc
      Real.sqrt (Kp₁ * lam0⁻¹) * (Real.sqrt Kp₂ * lam0⁻¹ * Real.sqrt (Kp₁ * lam0⁻¹))
          = (Real.sqrt (Kp₁ * lam0⁻¹) * Real.sqrt (Kp₁ * lam0⁻¹)) *
              (Real.sqrt Kp₂ * lam0⁻¹) := by ring
      _ = (Kp₁ * lam0⁻¹) * (Real.sqrt Kp₂ * lam0⁻¹) := by rw [hsq]
      _ = (Kp₁ * Real.sqrt Kp₂) * lam0⁻¹ ^ 2 := by ring
  have hcomb := hmono.trans (hwalk.trans (mul_le_mul hB_prod hpois_prod
    (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    (pow_nonneg (div_nonneg (mul_nonneg hC'.le hd.le) (Nat.cast_nonneg _)) 3)))
  refine hcomb.trans_eq ?_
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
  dsimp [lam0]
  field_simp [hd.ne', hc₁'.ne', hn_ne]

private lemma sbm_order_two_subboundary_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {C' c₁' d Kp₁ Kp₂ : ℝ}
    (hC' : 0 < C') (hc₁' : 0 < c₁') (hd : 0 < d) (hKp₁ : 0 < Kp₁) (hKp₂ : 0 < Kp₂)
    (hn_pos : 0 < Fintype.card V)
    (hPois1 : ∀ lam : ℝ≥0, 0 < lam →
      ∫ m : ℕ, (((m : ℝ) + 1) ^ 1)⁻¹ ∂(poissonMeasure lam) ≤ Kp₁ * (lam : ℝ)⁻¹ ^ 1)
    (hPois2 : ∀ lam : ℝ≥0, 0 < lam →
      ∫ m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹ ∂(poissonMeasure lam) ≤ Kp₂ * (lam : ℝ)⁻¹ ^ 2)
    (hA : ∀ u v : V, expectedAdjMatrix p u v ≤ C' * d / (Fintype.card V : ℝ))
    (hdeg_U : ∀ U : Finset V, U.card ≤ 3 → ∀ u ∈ U, (c₁' / 2) * d ≤ extExpectedDeg p U u)
    {i j : V} (hij : i ≠ j) :
    ∫ G in {G : SimpleGraph V | G.edist i j = ((1 : ℕ) : ℕ∞)},
        (G.moorePenroseSymmAdj ^ 2) i j ∂(inhomogeneousRandomMeasure V p) ≤
      (C' ^ 3 * (Kp₁ * Real.sqrt Kp₂) * (c₁' / 2)⁻¹ ^ 2) *
        (d / (Fintype.card V : ℝ) ^ 2) := by
  let μ := inhomogeneousRandomMeasure V p
  let S₁ : Set (SimpleGraph V) := {G : SimpleGraph V | G.edist i j = ((1 : ℕ) : ℕ∞)}
  let K_sub2 : ℝ := C' ^ 3 * (Kp₁ * Real.sqrt Kp₂) * (c₁' / 2)⁻¹ ^ 2
  have hK_nn : 0 ≤ K_sub2 := by positivity
  have hpt : ∀ G : SimpleGraph V,
      (G.moorePenroseSymmAdj ^ 2) i j =
        ∑ l ∈ (Finset.univ.erase i).erase j,
          G.moorePenroseSymmAdj i l * G.moorePenroseSymmAdj l j := by
    intro G
    rw [sq, Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ _)]
    intro l _ hl
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hl
    rcases hl with rfl | rfl
    · simp
    · simp
  change ∫ G in S₁, (G.moorePenroseSymmAdj ^ 2) i j ∂μ ≤ K_sub2 * (d / (Fintype.card V : ℝ) ^ 2)
  simp_rw [hpt]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hsum_le :
      ∑ l ∈ (Finset.univ.erase i).erase j,
          ∫ G in S₁, G.moorePenroseSymmAdj i l * G.moorePenroseSymmAdj l j ∂μ ≤
        ∑ _l ∈ (Finset.univ.erase i).erase j, K_sub2 * (d / (Fintype.card V : ℝ) ^ 3) := by
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    exact sbm_order_two_subboundary_term_le p hC' hc₁' hd hKp₁ hKp₂ hn_pos hPois1 hPois2 hA
      hdeg_U hli.symm hlj hij
  refine hsum_le.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (((Finset.univ.erase i).erase j).card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_le_univ ((Finset.univ.erase i).erase j)
  have hmul := mul_le_mul_of_nonneg_right hcard_le (by positivity :
    0 ≤ K_sub2 * (d / (Fintype.card V : ℝ) ^ 3))
  refine hmul.trans_eq ?_
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
  field_simp [hn_ne]

private lemma sbm_diag_quad_ge {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} {π : κ → ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hBnn : ∀ u v : κ, 0 ≤ B u v) (hπnn : ∀ u : κ, 0 ≤ π u)
    (hd_u_pos : ∀ u : κ, 0 < sbmDegreeVec B π u)
    (hdpos : 0 < sbmMeanDegree B π)
    (hd_le : ∀ u : κ, sbmDegreeVec B π u ≤ c₂ * sbmMeanDegree B π) :
    c₂⁻¹ ^ 2 * (sbmMeanDegree B π)⁻¹ ≤
      π ⬝ᵥ (sbmDegInvMat B π *ᵥ (B *ᵥ (sbmDegInvMat B π *ᵥ π))) := by
  rw [sbm_diag_quad_apply]
  have hden_pos : 0 < c₂ * sbmMeanDegree B π := mul_pos hc₂ hdpos
  have hinv_le : ∀ u : κ, (c₂ * sbmMeanDegree B π)⁻¹ ≤ (sbmDegreeVec B π u)⁻¹ :=
    fun u ↦ inv_anti₀ (hd_u_pos u) (hd_le u)
  have hsum_le :
      ∑ u : κ, ∑ v : κ,
          π u * ((c₂ * sbmMeanDegree B π)⁻¹ * B u v * (c₂ * sbmMeanDegree B π)⁻¹) * π v ≤
        ∑ u : κ, ∑ v : κ,
          π u * ((sbmDegreeVec B π u)⁻¹ * B u v * (sbmDegreeVec B π v)⁻¹) * π v := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    have hmul := mul_le_mul (hinv_le u) (hinv_le v)
      (inv_nonneg.mpr hden_pos.le) (inv_nonneg.mpr (hd_u_pos u).le)
    have h1 := mul_le_mul_of_nonneg_right hmul (hBnn u v)
    have h2 := mul_le_mul_of_nonneg_left h1 (hπnn u)
    have h3 := mul_le_mul_of_nonneg_right h2 (hπnn v)
    have hL :
        π u * ((c₂ * sbmMeanDegree B π)⁻¹ * B u v * (c₂ * sbmMeanDegree B π)⁻¹) * π v =
          π u * ((c₂ * sbmMeanDegree B π)⁻¹ * (c₂ * sbmMeanDegree B π)⁻¹ * B u v) * π v := by
      ring
    have hR :
        π u * ((sbmDegreeVec B π u)⁻¹ * B u v * (sbmDegreeVec B π v)⁻¹) * π v =
          π u * ((sbmDegreeVec B π u)⁻¹ * (sbmDegreeVec B π v)⁻¹ * B u v) * π v := by
      ring
    rw [hL, hR]
    exact h3
  have hlhs :
      (∑ u : κ, ∑ v : κ,
          π u * ((c₂ * sbmMeanDegree B π)⁻¹ * B u v * (c₂ * sbmMeanDegree B π)⁻¹) * π v) =
        c₂⁻¹ ^ 2 * (sbmMeanDegree B π)⁻¹ := by
    have hpull :
        (∑ u : κ, ∑ v : κ,
            π u * ((c₂ * sbmMeanDegree B π)⁻¹ * B u v * (c₂ * sbmMeanDegree B π)⁻¹) * π v) =
          (c₂ * sbmMeanDegree B π)⁻¹ ^ 2 * ∑ u : κ, π u * ∑ v : κ, B u v * π v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    have hmean : ∑ u : κ, π u * ∑ v : κ, B u v * π v = sbmMeanDegree B π := by
      simp only [sbmMeanDegree_def, sbmDegreeVec_apply]
    rw [hpull, hmean]
    field_simp [hc₂.ne', hdpos.ne']
  exact hlhs.symm.trans_le hsum_le

private lemma sbm_order_two_offdiag_step {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {ε₂ θ M_ij err_sub : ℝ} {i j : V} (hij : i ≠ j)
    (hD2_bound : (1 + ε₂) *
      ((expectedInvSqrtDegMatrix p * expectedAdjMatrix p *
          (dampedInvDegMatrix p * expectedAdjMatrix p) ^ 1 * expectedInvSqrtDegMatrix p) i j) ≤
        (1 + ε₂) * (1 + 2 * θ) * (1 + θ) * M_ij)
    (hn_b :
      ∫ G in {G : SimpleGraph V | G.edist i j = ((2 : ℕ) : ℕ∞)},
          (G.moorePenroseSymmAdj ^ 2) i j ∂(inhomogeneousRandomMeasure V p) ≤
        (1 + ε₂) * (expectedInvSqrtDegMatrix p * expectedAdjMatrix p *
            (dampedInvDegMatrix p * expectedAdjMatrix p) ^ (2 - 1) *
            expectedInvSqrtDegMatrix p) i j)
    (hn_sub :
      ∫ G in {G : SimpleGraph V | G.edist i j = ((1 : ℕ) : ℕ∞)},
          (G.moorePenroseSymmAdj ^ 2) i j ∂(inhomogeneousRandomMeasure V p) ≤ err_sub) :
    ∫ G, (G.moorePenroseSymmAdj ^ 2) i j ∂(inhomogeneousRandomMeasure V p) ≤
      (1 + ε₂) * (1 + 2 * θ) * (1 + θ) * M_ij + err_sub := by
  let μ := inhomogeneousRandomMeasure V p
  have hcond_eq : ∀ s : Set (SimpleGraph V),
      μ.real s * ∫ G, (G.moorePenroseSymmAdj ^ 2) i j ∂(μ[| s]) =
        ∫ G in s, (G.moorePenroseSymmAdj ^ 2) i j ∂μ := fun s ↦ by
    by_cases h0 : μ s = 0
    · have hm : μ.real s = 0 := by simp [measureReal_def, h0]
      have hres : μ.restrict s = 0 := Measure.restrict_eq_zero.mpr h0
      simp [hm, hres]
    · have hne : μ.real s ≠ 0 := by
        rw [measureReal_def]
        exact ENNReal.toReal_ne_zero.mpr ⟨h0, measure_ne_top μ s⟩
      rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
        ← measureReal_def, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [expect_pow_moorePenroseSymmAdj_eq_sum_edist p hij 2]
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hcond_eq, hcond_eq]
  have ht2 :
      ∫ G in {G : SimpleGraph V | G.edist i j = ((2 : ℕ) : ℕ∞)},
          (G.moorePenroseSymmAdj ^ 2) i j ∂μ ≤
        (1 + ε₂) * (1 + 2 * θ) * (1 + θ) * M_ij :=
    hn_b.trans hD2_bound
  linarith [hn_sub, ht2]

end Helpers

/-! ### Second-Order SBM Homophily Bound (`lemma:sbm_homophily`, `r = 2`) -/

section SecondOrder

/-- Second-order bound in `lemma:sbm_homophily` (`main.tex:1338`, `L1856–1898`, `L1915–1941`,
with the repaired second term `Cᵀ D⁻¹/² B (D⁻¹ - D⁻²(I - e⁻ᴰ)) Π B D⁻¹/² C`):
for a sparse SBM sequence with `(max 1 ⟨d_n⟩) ^ 4 = o(|V n|)`, unconditionally, asymptotically
`E[higherOrderHomophily G.moorePenroseSymmAdj 2 (y n)]` is bounded by
`(1 + ε₀ n) (1 + θ n)² (π_n ⬝ᵥ (D_n⁻¹ *ᵥ (B_n *ᵥ (D_n⁻¹ *ᵥ π_n)))) + (1 + ε₂ n) (1 + 2 θ n)
(1 + θ n) Tr(C_nᵀ D_n⁻¹/² B_n diag(sbmDampedDiagVec) Π_n B_n D_n⁻¹/² C_n)`. -/
theorem sbm_homophily_order_two_le {V κ : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    {B : ∀ n, Matrix (κ n) (κ n) ℝ} (hB : ∀ n, (B n).IsSymm)
    (π : ∀ n, κ n → ℝ) (y yHat : ∀ n, V n → κ n)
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
    (hdeg4 : (fun n ↦ (max 1 (expectedMeanDegree
      (sbmEdgeProb (B n) (hB n) (yHat n) (Fintype.card (V n))))) ^ 4) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ)) :
    let p := fun n ↦ sbmEdgeProb (B n) (hB n) (yHat n) (Fintype.card (V n))
    ∃ (ε₀ ε₂ θ : ℕ → ℝ),
      Tendsto ε₀ atTop (𝓝 0) ∧ Tendsto ε₂ atTop (𝓝 0) ∧
      Tendsto θ atTop (𝓝 0) ∧ (∀ n, 0 ≤ θ n) ∧
      ∀ᶠ n in atTop,
        ∫ G, higherOrderHomophily G.moorePenroseSymmAdj 2 (y n)
            ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
          (1 + ε₀ n) * (1 + θ n) ^ 2 *
            (π n ⬝ᵥ (sbmDegInvMat (B n) (π n) *ᵥ (B n *ᵥ (sbmDegInvMat (B n) (π n) *ᵥ π n)))) +
          (1 + ε₂ n) * (1 + 2 * θ n) * (1 + θ n) *
            ((confusionMatrix (y n) (yHat n))ᵀ * sbmDegInvSqrtMat (B n) (π n) * B n *
              Matrix.diagonal (sbmDampedDiagVec (B n) (π n)) * sbmPiMat (π n) * B n *
              sbmDegInvSqrtMat (B n) (π n) * confusionMatrix (y n) (yHat n)).trace := by
  intro p
  have hsp : IsSparseEnsemble V p :=
    isSparseEnsemble_sbmEdgeProb hB π yHat hcard hB_nn hB_le_n hπ_pos hπ_emp hd_pos hB_deg
      hdeg_cmp hmean_o
  obtain ⟨ε₂, hε₂, hbd_ev⟩ :=
    setIntegral_pow_moorePenroseSymmAdj_boundary_le (by norm_num : 1 ≤ 2) hsp
  obtain ⟨ε₀, hε₀, hdiag_ev⟩ := expect_pow_moorePenroseSymmAdj_two_diag_le hsp
  obtain ⟨Kp₁, hKp₁, hPois1⟩ :=
    SimpleGraph.exists_integral_inv_add_one_pow_poissonMeasure_mul_le (k := 1) le_rfl
  obtain ⟨Kp₂, hKp₂, hPois2⟩ :=
    SimpleGraph.exists_integral_inv_add_one_pow_poissonMeasure_mul_le (k := 2) (by norm_num)
  rcases hB_deg with ⟨C, hC, hB_C⟩
  rcases hdeg_cmp with ⟨c₁, c₂, hc₁, hc₁₂, hc_ev⟩
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  rcases (isSparseEnsemble_def V p).mp hsp with
    ⟨_, hmean_pos, hdeg_pos, ⟨C', hC', hA_le⟩, ⟨c₁', _, hc₁', _, hdeg_ev⟩, _⟩
  let K_sub2 : ℝ := C' ^ 3 * (Kp₁ * Real.sqrt Kp₂) * (c₁' / 2)⁻¹ ^ 2
  have hK_sub2_nn : 0 ≤ K_sub2 := by positivity
  let δ_sub : ℕ → ℝ := fun n ↦
    4 * K_sub2 * c₂ ^ 2 * ((max 1 (expectedMeanDegree (p n))) ^ 2 / (Fintype.card (V n) : ℝ))
  let ε₀' : ℕ → ℝ := fun n ↦ ε₀ n + (1 + ε₀ n) * δ_sub n
  let θ : ℕ → ℝ := fun n ↦ (2 * C / c₁) * (Fintype.card (V n) : ℝ)⁻¹
  have hθ_nn : ∀ n, 0 ≤ θ n := fun n ↦ by
    dsimp [θ]; exact mul_nonneg (by positivity) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hθ_lim : Tendsto θ atTop (𝓝 0) := by
    dsimp [θ]; simpa using (tendsto_inv_atTop_zero.comp hcard).const_mul (2 * C / c₁)
  have hcard_pos : ∀ᶠ n in atTop, 0 < Fintype.card (V n) :=
    (hcard.eventually_gt_atTop 0).mono fun n hn ↦ Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hn)
  have hδ_sub_lim : Tendsto δ_sub atTop (𝓝 0) := by
    have hq4 :
        Tendsto (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ 4 / (Fintype.card (V n) : ℝ))
          atTop (𝓝 0) :=
      hdeg4.tendsto_div_nhds_zero
    have hq2 :
        Tendsto (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ 2 / (Fintype.card (V n) : ℝ))
          atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq4
        (Eventually.of_forall fun n ↦ by positivity) (Eventually.of_forall fun n ↦ ?_)
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact pow_le_pow_right₀ (le_max_left 1 _) (by norm_num)
    simpa [δ_sub] using hq2.const_mul (4 * K_sub2 * c₂ ^ 2)
  have hε₀'_lim : Tendsto ε₀' atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ ε₀ n + (1 + ε₀ n) * δ_sub n) atTop (𝓝 (0 + (1 + 0) * 0)) :=
      hε₀.add (((tendsto_const_nhds (x := (1 : ℝ))).add hε₀).mul hδ_sub_lim)
    simpa [ε₀'] using hlim
  refine ⟨ε₀', ε₂, θ, hε₀'_lim, hε₂, hθ_lim, hθ_nn, ?_⟩
  have hC_small : ∀ᶠ n in atTop, 2 * C / (Fintype.card (V n) : ℝ) ≤ c₁ := by
    have h0 : Tendsto (fun n ↦ 2 * C / (Fintype.card (V n) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * C)).div_atTop hcard
    exact (h0.eventually (Iio_mem_nhds hc₁)).mono fun _ h ↦ h.le
  have hC_half : ∀ᶠ n in atTop, C / (Fintype.card (V n) : ℝ) ≤ 1 / 2 := by
    have h0 : Tendsto (fun n ↦ C / (Fintype.card (V n) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).div_atTop hcard
    exact (h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have hC'_small : ∀ᶠ n in atTop, 3 * C' / (Fintype.card (V n) : ℝ) ≤ c₁' / 2 := by
    have h0 : Tendsto (fun n ↦ 3 * C' / (Fintype.card (V n) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 3 * C')).div_atTop hcard
    exact (h0.eventually (Iio_mem_nhds (half_pos hc₁'))).mono fun _ h ↦ h.le
  have hε₀_half : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ 1 + ε₀ n := by
    have hlt := hε₀.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    exact hlt.mono fun n hn ↦ by
      change ε₀ n ∈ Metric.ball (0 : ℝ) (1 / 2) at hn
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hn
      linarith
  filter_upwards [hbd_ev, hdiag_ev, hε₀_half, sbm_eventually_nonneg_one_add hε₀,
    sbm_eventually_nonneg_one_add hε₂, hcard_pos, hmean_pos, hdeg_pos, hA_le, hdeg_ev, hB_nn,
    hB_le_n, hπ_pos, hπ_emp, hd_pos, hB_C, hc_ev, hC_small, hC_half, hC'_small] with
    n hn_b hn_diag h12ε₀ h1ε₀ h1ε₂ hn_pos hm_pos hdp hA_C hdv hBnn hB1 hπpos hπemp
    hdpos hBC hcev hCs hChalf hC's
  have hnR_pos : (0 : ℝ) < (Fintype.card (V n) : ℝ) := Nat.cast_pos.mpr hn_pos
  have hnR_ne : (Fintype.card (V n) : ℝ) ≠ 0 := hnR_pos.ne'
  have h0' : ∀ u v, 0 ≤ B n u v / (Fintype.card (V n) : ℝ) := fun u v ↦
    div_nonneg (hBnn u v) (Nat.cast_nonneg _)
  have h1' : ∀ u v, B n u v / (Fintype.card (V n) : ℝ) ≤ 1 := fun u v ↦
    (div_le_one hnR_pos).mpr (hB1 u v)
  have hd_u_pos : ∀ u : κ n, 0 < sbmDegreeVec (B n) (π n) u := fun u ↦ by
    have := (hcev u).1; have : 0 < c₁ * sbmMeanDegree (B n) (π n) := mul_pos hc₁ hdpos; linarith
  have hdeg_lb : ∀ u : κ n,
      0 < sbmDegreeVec (B n) (π n) u - B n u u / (Fintype.card (V n) : ℝ) ∧
      sbmDegreeVec (B n) (π n) u ≤
        (1 + θ n) * (sbmDegreeVec (B n) (π n) u - B n u u / (Fintype.card (V n) : ℝ)) := fun u ↦
    sbm_deg_lb_aux hn_pos hC hc₁ hdpos hCs rfl (fun w ↦ hBnn w w) (fun w ↦ hBC w w)
      (fun w ↦ (hcev w).1) u
  have hdeg_eq : ∀ i : V n, expectedDegreeVec (p n) i =
      sbmDegreeVec (B n) (π n) (yHat n i) - B n (yHat n i) (yHat n i) / (Fintype.card (V n) : ℝ) :=
    fun i ↦ expectedDegreeVec_sbmEdgeProb_apply (hB n) (π n) (yHat n) rfl h0' h1' hπemp i
  have hdiag_vec : ∀ i : V n,
      (expectedDegreeVec (p n) i)⁻¹ ≤ (1 + θ n) * (sbmDegreeVec (B n) (π n) (yHat n i))⁻¹ :=
    fun i ↦ by
      rw [hdeg_eq i, inv_le_iff_one_le_mul₀ (hdeg_lb (yHat n i)).1]
      have heq : (1 + θ n) * (sbmDegreeVec (B n) (π n) (yHat n i))⁻¹ *
          (sbmDegreeVec (B n) (π n) (yHat n i) -
            B n (yHat n i) (yHat n i) / (Fintype.card (V n) : ℝ)) =
          (1 + θ n) * (sbmDegreeVec (B n) (π n) (yHat n i) -
            B n (yHat n i) (yHat n i) / (Fintype.card (V n) : ℝ)) /
            sbmDegreeVec (B n) (π n) (yHat n i) := by ring
      rw [heq, one_le_div (hd_u_pos (yHat n i))]
      exact (hdeg_lb (yHat n i)).2
  have hdiag_tot := sbm_order_two_diag_tot hBnn hd_u_pos hπemp
    h1ε₀ (by linarith [hθ_nn n]) hdiag_vec
    (fun {i j} hij ↦ by
      rw [expectedAdjMatrix_sbmEdgeProb_apply_of_ne (hB n) (yHat n) rfl h0' h1' hij,
        sbmBlockExpectedAdj_apply])
    hn_diag
  let Mblk : Matrix (κ n) (κ n) ℝ :=
    sbmDegInvSqrtMat (B n) (π n) * B n * Matrix.diagonal (sbmDampedDiagVec (B n) (π n)) *
      sbmPiMat (π n) * B n * sbmDegInvSqrtMat (B n) (π n)
  let cscale : ℝ := (1 + ε₂ n) * (1 + 2 * θ n) * (1 + θ n)
  have hMblk_nn : ∀ u v, 0 ≤ Mblk u v := fun u v ↦ by
    dsimp [Mblk]
    rw [sbm_damped_blk_apply (B n) (π n) u v]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun w _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (hBnn u w)
          (sbmDampedDiagVec_nonneg (B n) (π n) w (hd_u_pos w).le)) (hπpos w).le) (hBnn w v)))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hcscale_nn : 0 ≤ cscale := by
    dsimp [cscale]
    exact mul_nonneg (mul_nonneg h1ε₂ (by linarith [hθ_nn n])) (by linarith [hθ_nn n])
  have hA_le_blk : ∀ a b : V n,
      expectedAdjMatrix (p n) a b ≤ sbmBlockExpectedAdj (B n) (yHat n) a b :=
    expectedAdjMatrix_sbmEdgeProb_le_sbmBlockExpectedAdj (hB n) (yHat n) rfl h0' h1'
  have hsbm_damped_le : ∀ i j : V n,
      (expectedInvSqrtDegMatrix (p n) * expectedAdjMatrix (p n) *
          (dampedInvDegMatrix (p n) * expectedAdjMatrix (p n)) ^ 1 *
          expectedInvSqrtDegMatrix (p n)) i j ≤
        (1 + 2 * θ n) * (1 + θ n) * liftBlockMatrix Mblk (yHat n) i j := fun i j ↦
    sbm_order_two_damped_le (π n) (yHat n) hBnn h0' hπemp hd_u_pos
      (hθ_nn n) hdeg_eq hdeg_lb hA_le_blk i j
  have hdeg_U : ∀ U : Finset (V n), U.card ≤ 3 → ∀ u ∈ U,
      (c₁' / 2) * expectedMeanDegree (p n) ≤ extExpectedDeg (p n) U u := fun U hU u hu ↦ by
    have hsum_U : ∑ x ∈ U, expectedAdjMatrix (p n) u x ≤ (c₁' / 2) * expectedMeanDegree (p n) := by
      calc
        ∑ x ∈ U, expectedAdjMatrix (p n) u x
            ≤ ∑ _x ∈ U, (C' * expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ)) :=
              Finset.sum_le_sum fun x _ ↦ hA_C u x
        _ = (U.card : ℝ) * (C' * expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * (C' * expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hU)
                (div_nonneg (mul_nonneg hC'.le hm_pos.le) hnR_pos.le)
        _ = (3 * C' / (Fintype.card (V n) : ℝ)) * expectedMeanDegree (p n) := by ring
        _ ≤ (c₁' / 2) * expectedMeanDegree (p n) := mul_le_mul_of_nonneg_right hC's hm_pos.le
    have := extExpectedDeg_add_sum_eq_expectedDegreeVec (p n) hu
    linarith [(hdv u).1]
  let err_sub : ℝ := K_sub2 * (expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ) ^ 2)
  have herr_sub_nn : 0 ≤ err_sub := by dsimp [err_sub]; positivity
  have hsub_bd : ∀ i j : V n, i ≠ j →
      ∫ G in {G : SimpleGraph (V n) | G.edist i j = ((1 : ℕ) : ℕ∞)},
          (G.moorePenroseSymmAdj ^ 2) i j ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
        err_sub := fun i j hij ↦
    sbm_order_two_subboundary_le (p n) hC' hc₁' hm_pos hKp₁ hKp₂ hn_pos hPois1 hPois2 hA_C
      hdeg_U hij
  have hoff_step : ∀ i j : V n, i ≠ j →
      ∫ G, (G.moorePenroseSymmAdj ^ 2) i j ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
        cscale * liftBlockMatrix Mblk (yHat n) i j + err_sub := fun i j hij ↦ by
    have hD2_bd : (1 + ε₂ n) * ((expectedInvSqrtDegMatrix (p n) * expectedAdjMatrix (p n) *
          (dampedInvDegMatrix (p n) * expectedAdjMatrix (p n)) ^ 1 *
          expectedInvSqrtDegMatrix (p n)) i j) ≤
        cscale * liftBlockMatrix Mblk (yHat n) i j :=
      (mul_le_mul_of_nonneg_left (hsbm_damped_le i j) h1ε₂).trans_eq (by dsimp [cscale]; ring)
    exact sbm_order_two_offdiag_step (p n) hij hD2_bd (hn_b i j hij) (hsub_bd i j hij)
  let g : V n → V n → ℝ := fun i j ↦ cscale * liftBlockMatrix Mblk (yHat n) i j
  have hg_nn : ∀ i j : V n, 0 ≤ g i j := fun i j ↦ by
    dsimp [g]; rw [liftBlockMatrix_apply]
    exact mul_nonneg hcscale_nn (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hMblk_nn _ _))
  have hg_mat : Matrix.of g = cscale • liftBlockMatrix Mblk (yHat n) := by
    ext i j; simp [g, Matrix.smul_apply, smul_eq_mul]
  have hbound := offdiag_sum_weighted_le_aux (fun G ↦ G.moorePenroseSymmAdj ^ 2)
    (inhomogeneousRandomMeasure (V n) (p n)) g hg_nn err_sub herr_sub_nn hoff_step (y n)
  have hwh : weightedHomophily (cscale • liftBlockMatrix Mblk (yHat n)) (y n) =
      cscale * weightedHomophily (liftBlockMatrix Mblk (yHat n)) (y n) := by
    simp_rw [weightedHomophily_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring
  have hhom : (fun G : SimpleGraph (V n) ↦ higherOrderHomophily G.moorePenroseSymmAdj 2 (y n)) =
      fun G ↦ weightedHomophily (G.moorePenroseSymmAdj ^ 2) (y n) := by
    funext G; exact higherOrderHomophily_def _ _ _
  have herr_mul : (Fintype.card (V n) : ℝ) * err_sub =
      K_sub2 * (expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ)) := by
    dsimp [err_sub]; field_simp [hnR_ne]
  rw [hhom]
  rw [hg_mat, hwh, weightedHomophily_liftBlockMatrix_eq_trace Mblk (y n) (yHat n),
    herr_mul] at hbound
  have hmul_assoc :
      ((confusionMatrix (y n) (yHat n))ᵀ * Mblk * confusionMatrix (y n) (yHat n)).trace =
        ((confusionMatrix (y n) (yHat n))ᵀ * sbmDegInvSqrtMat (B n) (π n) * B n *
          Matrix.diagonal (sbmDampedDiagVec (B n) (π n)) * sbmPiMat (π n) * B n *
          sbmDegInvSqrtMat (B n) (π n) * confusionMatrix (y n) (yHat n)).trace := by
    dsimp [Mblk]; simp only [Matrix.mul_assoc]
  rw [hmul_assoc] at hbound
  dsimp [cscale] at hbound
  have hsum_pi1 : ∑ u : κ n, π n u = 1 := by
    simpa [hπemp] using sum_empClassProp_eq_one (yHat n)
  have hsbm_mean_le : sbmMeanDegree (B n) (π n) ≤ 2 * expectedMeanDegree (p n) := by
    have hmean_eq := expectedMeanDegree_sbmEdgeProb (hB n) (π n) (yHat n) rfl hn_pos h0' h1' hπemp
    have hdiag_le :
        (Fintype.card (V n) : ℝ)⁻¹ * ∑ u : κ n, π n u * B n u u ≤
          (1 / 2 : ℝ) * sbmMeanDegree (B n) (π n) := by
      have hsum_le : ∑ u : κ n, π n u * B n u u ≤ C * sbmMeanDegree (B n) (π n) := by
        calc
          ∑ u : κ n, π n u * B n u u
              ≤ ∑ u : κ n, π n u * (C * sbmMeanDegree (B n) (π n)) :=
                Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hBC u u) (hπpos u).le
          _ = (∑ u : κ n, π n u) * (C * sbmMeanDegree (B n) (π n)) := (Finset.sum_mul _ _ _).symm
          _ = C * sbmMeanDegree (B n) (π n) := by rw [hsum_pi1, one_mul]
      calc
        (Fintype.card (V n) : ℝ)⁻¹ * ∑ u : κ n, π n u * B n u u
            ≤ (Fintype.card (V n) : ℝ)⁻¹ * (C * sbmMeanDegree (B n) (π n)) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hnR_pos.le)
        _ = (C / (Fintype.card (V n) : ℝ)) * sbmMeanDegree (B n) (π n) := by ring
        _ ≤ (1 / 2 : ℝ) * sbmMeanDegree (B n) (π n) :=
              mul_le_mul_of_nonneg_right hChalf hdpos.le
    rw [hmean_eq]
    linarith
  let diagQuad : ℝ :=
    π n ⬝ᵥ (sbmDegInvMat (B n) (π n) *ᵥ (B n *ᵥ (sbmDegInvMat (B n) (π n) *ᵥ π n)))
  have hdiag_ge : c₂⁻¹ ^ 2 * (sbmMeanDegree (B n) (π n))⁻¹ ≤ diagQuad :=
    sbm_diag_quad_ge hc₂ hBnn (fun u ↦ (hπpos u).le) hd_u_pos hdpos (fun u ↦ (hcev u).2)
  have hdiag_nn : 0 ≤ diagQuad :=
    (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hdpos.le)).trans hdiag_ge
  have h1_le_quad : 1 ≤ c₂ ^ 2 * sbmMeanDegree (B n) (π n) * diagQuad := by
    have hmul := mul_le_mul_of_nonneg_left hdiag_ge (mul_nonneg (sq_nonneg c₂) hdpos.le)
    refine le_trans (le_of_eq ?_) (hmul.trans_eq (by ring))
    field_simp [hc₂.ne', hdpos.ne']
  have h1_le_scale : 1 ≤ 2 * (1 + ε₀ n) * (1 + θ n) ^ 2 := by
    have h1 : 1 ≤ 2 * (1 + ε₀ n) := by linarith
    have h2 : 1 ≤ (1 + θ n) ^ 2 := one_le_pow₀ (by linarith [hθ_nn n])
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hsub_absorb :
      K_sub2 * (expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ)) ≤
        (1 + ε₀ n) * δ_sub n * (1 + θ n) ^ 2 * diagQuad := by
    have hsub_nn : 0 ≤ K_sub2 * (expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ)) := by
      positivity
    have hstep1 :
        K_sub2 * (expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ)) ≤
          K_sub2 * (expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ)) *
            (c₂ ^ 2 * sbmMeanDegree (B n) (π n) * diagQuad) :=
      le_mul_of_one_le_right hsub_nn h1_le_quad
    have hstep2 :
        K_sub2 * (expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ)) *
            (c₂ ^ 2 * sbmMeanDegree (B n) (π n) * diagQuad) ≤
          (K_sub2 * (expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ)) *
            (c₂ ^ 2 * sbmMeanDegree (B n) (π n) * diagQuad)) *
            (2 * (1 + ε₀ n) * (1 + θ n) ^ 2) :=
      le_mul_of_one_le_right (mul_nonneg hsub_nn
        (mul_nonneg (mul_nonneg (sq_nonneg _) hdpos.le) hdiag_nn)) h1_le_scale
    have hprod_le :
        sbmMeanDegree (B n) (π n) * expectedMeanDegree (p n) ≤
          2 * (max 1 (expectedMeanDegree (p n))) ^ 2 := by
      have hd_max : expectedMeanDegree (p n) ≤ max 1 (expectedMeanDegree (p n)) := le_max_right _ _
      have hsbm_max : sbmMeanDegree (B n) (π n) ≤ 2 * max 1 (expectedMeanDegree (p n)) :=
        hsbm_mean_le.trans (mul_le_mul_of_nonneg_left hd_max (by norm_num))
      exact (mul_le_mul hsbm_max hd_max hm_pos.le (by positivity)).trans_eq (by ring)
    have hδ_ge :
        2 * K_sub2 * c₂ ^ 2 *
            (sbmMeanDegree (B n) (π n) * expectedMeanDegree (p n) /
              (Fintype.card (V n) : ℝ)) ≤
          δ_sub n := by
      have hdiv := div_le_div_of_nonneg_right hprod_le hnR_pos.le
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * K_sub2 * c₂ ^ 2)
      refine hmul.trans_eq ?_
      dsimp [δ_sub]
      ring
    have hrew :
        K_sub2 * (expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ)) *
            (c₂ ^ 2 * sbmMeanDegree (B n) (π n) * diagQuad) *
            (2 * (1 + ε₀ n) * (1 + θ n) ^ 2) =
          (1 + ε₀ n) * (2 * K_sub2 * c₂ ^ 2 *
            (sbmMeanDegree (B n) (π n) * expectedMeanDegree (p n) /
              (Fintype.card (V n) : ℝ))) *
            (1 + θ n) ^ 2 * diagQuad := by
      ring
    have hstep3 := hstep1.trans (hstep2.trans_eq hrew)
    have hmul_scale := mul_le_mul_of_nonneg_left hδ_ge h1ε₀
    have hmul_th := mul_le_mul_of_nonneg_right hmul_scale (sq_nonneg (1 + θ n))
    have hmul_q := mul_le_mul_of_nonneg_right hmul_th hdiag_nn
    refine hstep3.trans (hmul_q.trans_eq' ?_)
    ring
  have hdiag_comb :
      (1 + ε₀ n) * (1 + θ n) ^ 2 * diagQuad +
          K_sub2 * (expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ)) ≤
        (1 + ε₀' n) * (1 + θ n) ^ 2 * diagQuad := by
    have heq :
        (1 + ε₀' n) * (1 + θ n) ^ 2 * diagQuad =
          (1 + ε₀ n) * (1 + θ n) ^ 2 * diagQuad +
            (1 + ε₀ n) * δ_sub n * (1 + θ n) ^ 2 * diagQuad := by
      dsimp [ε₀']
      ring
    linarith [hsub_absorb]
  change ∫ G, weightedHomophily (G.moorePenroseSymmAdj ^ 2) (y n)
      ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤ _
  linarith [hbound, hdiag_tot, hdiag_comb]

/-- Discrepancy witness for `lemma:sbm_homophily` (`main.tex:1338, 1934, 1940`):
with `π = ![1/2, 1/2]`, `B = ![![0, 4], ![4, 12]]` (so `D = diag(2, 8)`), and confusion matrix
`C = ![![1/4, 1/4], ![1/4, 1/4]]` (`Cᵀ 1 = π`), the repaired symmetric trace
`Tr(Cᵀ D⁻¹/² B W Π B D⁻¹/² C)` strictly differs from the printed left-`D⁻¹`-only trace
`Tr(Cᵀ D⁻¹ B W Π B C)` by `(3/8) * W 1 1 > 0` (`main.tex:1338, 1934, 1940`). -/
theorem sbm_homophily_two_d_matrix_counterexample :
    let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 4], ![4, 12]]
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (sbmDampedDiagVec B π)
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 4, 1 / 4], ![1 / 4, 1 / 4]]
    ((Cᵀ * sbmDegInvSqrtMat B π * B * W * sbmPiMat π * B * sbmDegInvSqrtMat B π * C).trace ≠
      (Cᵀ * sbmDegInvMat B π * B * W * sbmPiMat π * B * C).trace) := by
  dsimp only
  set π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 4], ![4, 12]]
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (sbmDampedDiagVec B π)
  set C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 4, 1 / 4], ![1 / 4, 1 / 4]]
  have hd0 : sbmDegreeVec B π 0 = 2 := by norm_num [sbmDegreeVec_apply, Fin.sum_univ_two, B, π]
  have hd1 : sbmDegreeVec B π 1 = 8 := by norm_num [sbmDegreeVec_apply, Fin.sum_univ_two, B, π]
  have hw1 : 0 < sbmDampedDiagVec B π 1 := by
    rw [sbmDampedDiagVec_def, hd1]
    have hpos : 0 < Real.exp (-8) := Real.exp_pos (-8)
    have hexp : Real.exp (-8) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith
  have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hs8 : (Real.sqrt 8)⁻¹ * (Real.sqrt 8)⁻¹ = (8 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hs28 : (Real.sqrt 2)⁻¹ * (Real.sqrt 8)⁻¹ = (4 : ℝ)⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 8 = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hd0' : sbmDegreeVec (Matrix.of ![![0, 4], ![4, 12]]) ![1 / 2, 1 / 2] 0 = 2 := hd0
  have hd1' : sbmDegreeVec (Matrix.of ![![0, 4], ![4, 12]]) ![1 / 2, 1 / 2] 1 = 8 := hd1
  have htr1 :
      (Cᵀ * sbmDegInvSqrtMat B π * B * W * sbmPiMat π * B * sbmDegInvSqrtMat B π * C).trace =
        (1 / 8 : ℝ) * sbmDampedDiagVec B π 0 + (25 / 8 : ℝ) * sbmDampedDiagVec B π 1 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply,
      sbmPiMat_def, sbmDegInvSqrtMat_def, Matrix.diagonal_apply, W, C, B, π]
    norm_num [hd0', hd1']
    have hsq : ∀ a b : ℝ,
        (1 / 4 * (Real.sqrt 2)⁻¹ * 4 + 1 / 4 * (Real.sqrt 8)⁻¹ * 12) * b * (1 / 2) * 4 *
              (Real.sqrt 2)⁻¹ * (1 / 4) +
            (1 / 4 * (Real.sqrt 8)⁻¹ * 4 * a * (1 / 2) * 4 +
              (1 / 4 * (Real.sqrt 2)⁻¹ * 4 + 1 / 4 * (Real.sqrt 8)⁻¹ * 12) * b * (1 / 2) * 12) *
              (Real.sqrt 8)⁻¹ * (1 / 4) +
          ((1 / 4 * (Real.sqrt 2)⁻¹ * 4 + 1 / 4 * (Real.sqrt 8)⁻¹ * 12) * b * (1 / 2) * 4 *
                (Real.sqrt 2)⁻¹ * (1 / 4) +
              (1 / 4 * (Real.sqrt 8)⁻¹ * 4 * a * (1 / 2) * 4 +
                (1 / 4 * (Real.sqrt 2)⁻¹ * 4 + 1 / 4 * (Real.sqrt 8)⁻¹ * 12) * b * (1 / 2) * 12) *
                (Real.sqrt 8)⁻¹ * (1 / 4)) =
          ((Real.sqrt 8)⁻¹ * (Real.sqrt 8)⁻¹) * (a + 9 * b) +
            ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * b +
            ((Real.sqrt 2)⁻¹ * (Real.sqrt 8)⁻¹) * (6 * b) := fun a b ↦ by ring
    rw [hsq, hs2, hs8, hs28]
    ring
  have htr2 :
      (Cᵀ * sbmDegInvMat B π * B * W * sbmPiMat π * B * C).trace =
        (1 / 8 : ℝ) * sbmDampedDiagVec B π 0 + (7 / 2 : ℝ) * sbmDampedDiagVec B π 1 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply,
      sbmPiMat_def, sbmDegInvMat_def, Matrix.diagonal_apply, W, C, B, π]
    norm_num [hd0', hd1']
    ring
  rw [htr1, htr2]
  linarith

end SecondOrder

end Papers.arxiv_2508_17822
