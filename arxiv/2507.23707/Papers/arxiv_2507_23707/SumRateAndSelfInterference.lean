module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Luis Garrido Cavalcante, Tomasz
   Piotrowski, Slawomir Stanczak, "Cellular, Cell-less, and Everything in Between: A Unified
   Framework for Utility Region Analysis in Wireless Networks", arXiv:2507.23707 (v6),
   https://arxiv.org/abs/2507.23707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.InverseZMatrix
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2507_23707.ConjectureCounterexample
public import Papers.arxiv_2507_23707.PowerConstrainedRegions

import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Self-Interference, Z-Compatibility, Sum-Rate Maximization, and Hidden Rate Convexity

Formalization of Sections IV.A (`sect.impact`, Corollary 3 `cor.selfint`), IV.B
(`sect.Zcompat`, convexity certificates from channel Z-compatibility), and IV.E
(`subsect.sum`, weighted sum-rate maximization `eq.sumrate`, optimal power recovery, and
Remark 7 `remark.design`, `scheduling.tex` lines 670–698 and
727–746) of Cavalcante, Piotrowski, and Stańczak, `arXiv:2507.23707v6`.

## Main declarations

* `exists_selfInterference_threshold_convex_regions`,
  `AffineUplinkNetwork.addSelfInterference`,
  `AffineUplinkNetwork.exists_selfInterference_threshold_convex_regions`: Corollary 3
  (`cor.selfint`, `scheduling.tex:677–682`), showing that sufficiently large nonnegative diagonal
  self-interference renders all unconstrained and polyhedrally power-constrained SINR and rate
  regions (and their closures) convex whenever all links interfere with each other.
* `AffineUplinkNetwork.convex_regionsNoConstraint_of_isZCompatibleNoConstraint`,
  `AffineUplinkNetwork.convex_and_compact_regions_of_isZCompatibleWithConstraint`: Section IV.B
  (`sect.Zcompat`, `scheduling.tex:695–698`) convexity certificates from channel Z-compatibility.
* `weightedSumRate`, `IsNormCoupledPair.exists_isMaxOn_weightedSumRate_closure_rateRegion`,
  `isMaxOn_weightedSumRate_of_isLocalMaxOn_of_convex`,
  `IsNormInducing.isMaxOn_weightedSumRate_of_isLocalMaxOn`,
  `IsNormCoupledPair.isWeakPareto_rateRegion_of_isMaxOn_weightedSumRate`,
  `IsNormInducing.inducedMinkowskiNorm_expSubOneVec_eq_one_of_isMaxOn_weightedSumRate`,
  `IsNormCoupledPair.existsUnique_optimalPower_of_mem_closure_rateRegion`,
  `IsNormCoupledPair.existsUnique_optimalPower_of_isMaxOn_weightedSumRate`: Section IV.E
  (`subsect.sum`, `eq.sumrate`, `scheduling.tex:727–739`) global existence, local-to-global
  optimality under closed rate-region convexity, weak Pareto boundary membership, induced-norm
  equality, and unique optimal transmit power recovery with full power-budget utilization.
* `hiddenConvexityMatrix`, `hiddenConvexityBaseMatrix`, `hiddenConvexityNoiseVec`,
  `hiddenConvexityNorm`, `hiddenConvexityInterferenceMap`, `hiddenConvexityNormMap`,
  `hiddenConvexityNormMap_spectralGauge_le_one_iff`,
  `not_convex_closure_sinrRegion_hiddenConvexityNormMap`,
  `not_convexOn_posOrthant_spectralGauge_hiddenConvexityNormMap`,
  `not_isNormInducing_hiddenConvexityNormMap`,
  `convex_closure_rateRegion_hiddenConvexityNormMap`,
  `exists_normCoupledPair_convex_closure_rateRegion_not_convex_sinrRegion`,
  `exists_affineUplinkNetwork_hidden_convex_closure_rateRegion`: Remark 7
  (`remark.design`, `scheduling.tex:742–745`), proving rigorously that `closure (rateRegion TNorm)`
  can be convex even when neither `closure (sinrRegion TNorm)` nor `spectralGauge TNorm` is convex.
* `weightedMaxMinUtility`, `IsStandardInterference.weightedMaxMin_eq_inv_conditionalEigenvalue`,
  `timeSharing_mem_of_convex`, `timeSharing_weightedMaxMinUtility_le_of_convex`,
  `timeSharing_strictly_improves_on_hiddenConvexity`: Section I.A (`eq.utility`, `eq.maxmin`,
  `fig.maxmin`, `scheduling.tex:97–128`) general nonlinear weighted max-min fairness solution via
  the Krause conditional eigenpair and characterization of when time sharing improves fairness.

## Source correspondence

* Source: `scheduling.tex` (`arXiv:2507.23707v6`).
* Section I.A (`sect.overview`), Eqs. (1)–(2) (`eq.utility`, `eq.maxmin`), Fig. 1 (`fig.maxmin`),
  Section IV.A (`sect.impact`), Corollary 3 (`cor.selfint`), Section IV.B (`sect.Zcompat`),
  Definition 6 (`def.ch_compatible`), Section IV.E (`subsect.sum`), Eq. (37) (`eq.sumrate`),
  Remark 7 (`remark.design`).
-/

public section

namespace Papers.arxiv_2507_23707

open Filter Set
open scoped Matrix Topology

section PrivateHelpers

variable {N : ℕ}

private lemma ort_at {x : Fin N → ℝ} (hx : x ∈ orthant N) (i : Fin N) : 0 ≤ x i :=
  mem_orthant_iff.mp hx i

private lemma mk_ort {x : Fin N → ℝ} (h : ∀ i, 0 ≤ x i) : x ∈ orthant N :=
  mem_orthant_iff.mpr h

private lemma pos_at {x : Fin N → ℝ} (hx : x ∈ posOrthant N) (i : Fin N) : 0 < x i :=
  mem_posOrthant_iff.mp hx i

private lemma mk_pos {x : Fin N → ℝ} (h : ∀ i, 0 < x i) : x ∈ posOrthant N :=
  mem_posOrthant_iff.mpr h

private lemma spectralGauge_congr_orthant {G₁ G₂ : (Fin N → ℝ) → (Fin N → ℝ)}
    (heq : ∀ x ∈ orthant N, G₁ x = G₂ x) (s : Fin N → ℝ) :
    spectralGauge G₁ s = spectralGauge G₂ s := by
  simp only [spectralGauge_apply, nlSpectralRadius_def]
  congr 1; ext μ
  exact and_congr_right fun _ ↦ exists_congr fun x ↦ and_congr_right fun hx ↦
    and_congr_right fun _ ↦ by rw [heq x hx]

private lemma continuous_weightedSumRate (w : Fin N → ℝ) :
    Continuous (fun r : Fin N → ℝ ↦ w ⬝ᵥ r) := by
  have h : ∀ s : Finset (Fin N), Continuous (fun r : Fin N → ℝ ↦ ∑ i ∈ s, w i * r i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (continuous_const.mul (continuous_apply i)).add ih
  simpa [dotProduct] using h Finset.univ

end PrivateHelpers

/-! ### 1. Section IV.A (`sect.impact`, `cor.selfint`): Impact of Self-Interference -/

section SelfInterference

variable {N K : ℕ}

private lemma one_add_pos_of_offDiag_pos {M : Matrix (Fin N) (Fin N) ℝ}
    (hM_nn : ∀ i j, 0 ≤ M i j) (hM_off : ∀ i j, i ≠ j → 0 < M i j) (i j : Fin N) :
    0 < ((1 : Matrix (Fin N) (Fin N) ℝ) + M) i j := by
  by_cases hij : i = j
  · subst hij
    have hnn := hM_nn i i
    simp only [Matrix.add_apply, Matrix.one_apply_eq]
    linarith
  · simp only [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add]
    exact hM_off i j hij

private lemma diagonal_add_eq_shift_add_diagonal (s : Fin N → ℝ) (α : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix.diagonal s + M =
      (α • (1 : Matrix (Fin N) (Fin N) ℝ) + (1 + M)) +
        Matrix.diagonal (fun i ↦ s i - (1 + α)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    ring
  · simp [hij]

private lemma exists_isInverseZMatrix_of_selfInterference_ge [NeZero K]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM_nn : ∀ i j, 0 ≤ M i j)
    (hM_off : ∀ i j, i ≠ j → 0 < M i j) {u : Fin N → ℝ} (hu : u ∈ posOrthant N)
    {a : Fin K → Fin N → ℝ} (ha : ∀ k, a k ∈ orthant N) :
    ∃ s_min ∈ orthant N, ∀ s_diag ∈ orthant N, s_min ≤ s_diag →
      (Matrix.diagonal s_diag + M).IsInverseZMatrix ∧
      ∀ k : Fin K, (Matrix.diagonal s_diag + M + Matrix.vecMulVec u (a k)).IsInverseZMatrix := by
  have h1M_pos : ∀ i j : Fin N, 0 < ((1 : Matrix (Fin N) (Fin N) ℝ) + M) i j :=
    one_add_pos_of_offDiag_pos hM_nn hM_off
  obtain ⟨α₀, hα₀_pos, hα₀_im⟩ := Matrix.exists_pos_smul_add_isInverseMMatrix h1M_pos
  have h1Mk_pos : ∀ k : Fin K, ∀ i j : Fin N,
      0 < ((1 : Matrix (Fin N) (Fin N) ℝ) + (M + Matrix.vecMulVec u (a k))) i j := fun k i j ↦ by
    have hnn_k : ∀ r c, 0 ≤ (M + Matrix.vecMulVec u (a k)) r c := fun r c ↦
      add_nonneg (hM_nn r c) (mul_nonneg (pos_at hu r).le (ort_at (ha k) c))
    have hoff_k : ∀ r c, r ≠ c → 0 < (M + Matrix.vecMulVec u (a k)) r c := fun r c hrc ↦
      add_pos_of_pos_of_nonneg (hM_off r c hrc) (mul_nonneg (pos_at hu r).le (ort_at (ha k) c))
    exact one_add_pos_of_offDiag_pos hnn_k hoff_k i j
  have hα_ex : ∀ k : Fin K, ∃ α : ℝ, 0 < α ∧
      (α • (1 : Matrix (Fin N) (Fin N) ℝ) +
        (1 + (M + Matrix.vecMulVec u (a k)))).IsInverseMMatrix :=
    fun k ↦ Matrix.exists_pos_smul_add_isInverseMMatrix (h1Mk_pos k)
  choose α hα_pos hα_im using hα_ex
  let α_sup : ℝ := Finset.univ.sup' Finset.univ_nonempty α
  let α_bar : ℝ := 1 + max α₀ α_sup
  have hα_bar_nonneg : 0 ≤ α_bar := by
    have h0 : 0 < max α₀ α_sup := lt_of_lt_of_le hα₀_pos (le_max_left _ _)
    dsimp only [α_bar]; linarith
  refine ⟨fun _ ↦ α_bar, mk_ort fun _ ↦ hα_bar_nonneg, fun s_diag _ hs_ge ↦ ⟨?_, fun k ↦ ?_⟩⟩
  · have hd_nn : ∀ i : Fin N, 0 ≤ s_diag i - (1 + α₀) := fun i ↦ by
      have hsi : α_bar ≤ s_diag i := hs_ge i
      have hle : α₀ ≤ max α₀ α_sup := le_max_left _ _
      dsimp only [α_bar] at hsi
      linarith
    rw [diagonal_add_eq_shift_add_diagonal s_diag α₀ M]
    exact (hα₀_im.add_diagonal hd_nn).isInverseZMatrix
  · have hαk_le : α k ≤ α_sup := Finset.le_sup' α (Finset.mem_univ k)
    have hd_nn : ∀ i : Fin N, 0 ≤ s_diag i - (1 + α k) := fun i ↦ by
      have hsi : α_bar ≤ s_diag i := hs_ge i
      have hle : α k ≤ max α₀ α_sup := hαk_le.trans (le_max_right _ _)
      dsimp only [α_bar] at hsi
      linarith
    have hsplit : Matrix.diagonal s_diag + M + Matrix.vecMulVec u (a k) =
        Matrix.diagonal s_diag + (M + Matrix.vecMulVec u (a k)) := by
      rw [add_assoc]
    rw [hsplit, diagonal_add_eq_shift_add_diagonal s_diag (α k) (M + Matrix.vecMulVec u (a k))]
    exact ((hα_im k).add_diagonal hd_nn).isInverseZMatrix

/-- **Corollary 3 (`cor.selfint`, `scheduling.tex:677–682`)**: for any entrywise nonnegative
interference matrix `M` with strictly positive off-diagonal entries, noise vector
`u ∈ posOrthant N`, and polyhedral monotone norm `ν` represented by `a : Fin K → Fin N → ℝ`, there
exists a nonnegative self-interference threshold `s_min ∈ orthant N` such that for every diagonal
self-interference addition `s_diag ∈ orthant N` with `s_min ≤ s_diag`, setting
`M' := Matrix.diagonal s_diag + M`, `T' p := M' *ᵥ p + u`, and `TNorm' p := M' *ᵥ p + ν p • u`:
1. `M'` and every `M' + Matrix.vecMulVec u (a k)` are inverse Z-matrices;
2. `TNorm'` is norm-inducing;
3. all six utility regions `sinrRegionNoConstraint T'`, `rateRegionNoConstraint T'`,
   `sinrRegion TNorm'`, `rateRegion TNorm'`, `closure (sinrRegion TNorm')`, and
   `closure (rateRegion TNorm')` are convex. -/
theorem exists_selfInterference_threshold_convex_regions [NeZero N] [NeZero K]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM_nn : ∀ i j, 0 ≤ M i j)
    (hM_off : ∀ i j, i ≠ j → 0 < M i j) {u : Fin N → ℝ} (hu : u ∈ posOrthant N)
    {ν : MonotoneNorm N} {a : Fin K → Fin N → ℝ} (hpoly : IsPolyhedralMonotoneNorm ν K a) :
    ∃ s_min ∈ orthant N, ∀ s_diag ∈ orthant N, s_min ≤ s_diag →
      let M' : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal s_diag + M
      let T' : (Fin N → ℝ) → (Fin N → ℝ) := fun p ↦ M' *ᵥ p + u
      let TNorm' : (Fin N → ℝ) → (Fin N → ℝ) := fun p ↦ M' *ᵥ p + ν p • u
      M'.IsInverseZMatrix ∧
        (∀ k : Fin K, (M' + Matrix.vecMulVec u (a k)).IsInverseZMatrix) ∧
        IsNormInducing TNorm' ∧
        Convex ℝ (sinrRegionNoConstraint T') ∧
        Convex ℝ (rateRegionNoConstraint T') ∧
        Convex ℝ (sinrRegion TNorm') ∧
        Convex ℝ (rateRegion TNorm') ∧
        Convex ℝ (closure (sinrRegion TNorm')) ∧
        Convex ℝ (closure (rateRegion TNorm')) := by
  obtain ⟨_, ha, _⟩ := isPolyhedralMonotoneNorm_iff.mp hpoly
  obtain ⟨s_min, hs_min_ort, hthresh⟩ :=
    exists_isInverseZMatrix_of_selfInterference_ge hM_nn hM_off hu (fun k ↦ (ha k).1)
  refine ⟨s_min, hs_min_ort, fun s_diag hs_ort hs_ge ↦ ?_⟩
  intro M' T' TNorm'
  obtain ⟨hM'_inv, hMk'_inv⟩ := hthresh s_diag hs_ort hs_ge
  have hM'_nn : ∀ i j : Fin N, 0 ≤ M' i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [M', Matrix.add_apply, Matrix.diagonal_apply_eq]
      exact add_nonneg (ort_at hs_ort i) (hM_nn i i)
    · simp only [M', Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add]
      exact hM_nn i j
  -- Build an `AffineUplinkNetwork N` with `interferenceMatrix = M'` and `noiseVec = u`
  -- to invoke Corollaries 1 and 2 (`cor.setr`, `cor.withpc`) directly.
  let net : AffineUplinkNetwork N :=
    { signalGain := fun _ ↦ 1
      signalGain_mem_posOrthant := mk_pos fun _ ↦ zero_lt_one
      crossCoupling := M'ᵀ
      crossCoupling_nonneg := fun i j ↦ hM'_nn j i
      noisePower := u
      noisePower_mem_posOrthant := hu }
  have hnet_M : net.interferenceMatrix = M' := by
    ext i j
    rw [AffineUplinkNetwork.interferenceMatrix_apply]
    simp [net]
  have hnet_u : net.noiseVec = u := by
    ext i
    rw [AffineUplinkNetwork.noiseVec_apply]
    simp [net]
  have hnet_T : net.toUplinkNetwork.interferenceMap = T' := by
    ext p i
    rw [net.interferenceMap_eq p, hnet_M, hnet_u]
  have hnet_TNorm : net.toUplinkNetwork.associatedNormMap ν = TNorm' := by
    ext p i
    rw [net.associatedNormMap_eq ν p, hnet_M, hnet_u]
  have hNI : IsNormInducing TNorm' :=
    hnet_TNorm ▸ net.isNormInducing_associatedNormMap_of_isInverseZMatrix hpoly
      (fun k ↦ by rw [hnet_M, hnet_u]; exact hMk'_inv k)
  have hunc := net.convex_sinrAndRateRegionNoConstraint_of_isInverseZMatrix
    (hnet_M.symm ▸ hM'_inv)
  rw [hnet_T] at hunc
  exact ⟨hM'_inv, hMk'_inv, hNI, hunc.1, hunc.2, hNI.convex_sinrRegion, hNI.convex_rateRegion,
    hNI.convex_closure_sinrRegion, hNI.convex_closure_rateRegion⟩

/-- Adding diagonal self-interference `s_diag ∈ orthant N` to an `AffineUplinkNetwork N` by
increasing each user's self-coupling `crossCoupling n n` by `signalGain n * s_diag n`, shifting
`interferenceMatrix` to `Matrix.diagonal s_diag + net.interferenceMatrix` while preserving
`noiseVec`. -/
def AffineUplinkNetwork.addSelfInterference (net : AffineUplinkNetwork N)
    {s_diag : Fin N → ℝ} (hs : s_diag ∈ orthant N) : AffineUplinkNetwork N where
  signalGain := net.signalGain
  signalGain_mem_posOrthant := net.signalGain_mem_posOrthant
  crossCoupling := net.crossCoupling + Matrix.diagonal (fun n ↦ net.signalGain n * s_diag n)
  crossCoupling_nonneg := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
      exact add_nonneg (net.crossCoupling_nonneg i i)
        (mul_nonneg (pos_at net.signalGain_mem_posOrthant i).le (ort_at hs i))
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero]
      exact net.crossCoupling_nonneg i j
  noisePower := net.noisePower
  noisePower_mem_posOrthant := net.noisePower_mem_posOrthant

/-- `addSelfInterference` shifts `net.interferenceMatrix` by `Matrix.diagonal s_diag`. -/
@[simp]
theorem AffineUplinkNetwork.addSelfInterference_interferenceMatrix (net : AffineUplinkNetwork N)
    {s_diag : Fin N → ℝ} (hs : s_diag ∈ orthant N) :
    (net.addSelfInterference hs).interferenceMatrix =
      Matrix.diagonal s_diag + net.interferenceMatrix := by
  ext i j
  rw [AffineUplinkNetwork.interferenceMatrix_apply, Matrix.add_apply,
    AffineUplinkNetwork.interferenceMatrix_apply]
  by_cases hij : i = j
  · subst hij
    have hbi : net.signalGain i ≠ 0 := (pos_at net.signalGain_mem_posOrthant i).ne'
    simp only [AffineUplinkNetwork.addSelfInterference, Matrix.add_apply, Matrix.diagonal_apply_eq]
    field_simp [hbi]
    ring
  · simp [AffineUplinkNetwork.addSelfInterference, hij, Ne.symm hij]

/-- `addSelfInterference` preserves `net.noiseVec`. -/
@[simp]
theorem AffineUplinkNetwork.addSelfInterference_noiseVec (net : AffineUplinkNetwork N)
    {s_diag : Fin N → ℝ} (hs : s_diag ∈ orthant N) :
    (net.addSelfInterference hs).noiseVec = net.noiseVec := by
  ext i
  rw [AffineUplinkNetwork.noiseVec_apply, AffineUplinkNetwork.noiseVec_apply]
  have hsg : (net.addSelfInterference hs).signalGain i = net.signalGain i := rfl
  have hnp : (net.addSelfInterference hs).noisePower i = net.noisePower i := rfl
  rw [hsg, hnp]

/-- **Corollary 3 (`cor.selfint`, `AffineUplinkNetwork` form, `scheduling.tex:677–682`)**: for any
`AffineUplinkNetwork N` with strictly positive off-diagonal interference entries and any polyhedral
monotone norm `ν`, there exists `s_min ∈ orthant N` such that for every `s_diag ∈ orthant N` with
`s_min ≤ s_diag`, the self-interference-perturbed network `net' := net.addSelfInterference hs` has
convex unconstrained and power-constrained SINR and rate regions (and convex, compact closures). -/
theorem AffineUplinkNetwork.exists_selfInterference_threshold_convex_regions [NeZero N] [NeZero K]
    (net : AffineUplinkNetwork N)
    (hM_off : ∀ i j, i ≠ j → 0 < net.interferenceMatrix i j)
    {ν : MonotoneNorm N} {a : Fin K → Fin N → ℝ} (hpoly : IsPolyhedralMonotoneNorm ν K a) :
    ∃ s_min ∈ orthant N, ∀ (s_diag : Fin N → ℝ) (hs : s_diag ∈ orthant N), s_min ≤ s_diag →
      let net' := net.addSelfInterference hs
      IsZCompatibleNoConstraint net'.interferenceMatrix ∧
        IsZCompatibleWithConstraint net'.interferenceMatrix net'.noiseVec a ∧
        Convex ℝ (sinrRegionNoConstraint net'.toUplinkNetwork.interferenceMap) ∧
        Convex ℝ (rateRegionNoConstraint net'.toUplinkNetwork.interferenceMap) ∧
        Convex ℝ (sinrRegion (net'.toUplinkNetwork.associatedNormMap ν)) ∧
        Convex ℝ (rateRegion (net'.toUplinkNetwork.associatedNormMap ν)) ∧
        Convex ℝ (closure (sinrRegion (net'.toUplinkNetwork.associatedNormMap ν))) ∧
        Convex ℝ (closure (rateRegion (net'.toUplinkNetwork.associatedNormMap ν))) := by
  obtain ⟨_, ha, _⟩ := isPolyhedralMonotoneNorm_iff.mp hpoly
  obtain ⟨s_min, hs_min_ort, hthresh⟩ :=
    exists_isInverseZMatrix_of_selfInterference_ge net.interferenceMatrix_nonneg hM_off
      net.noiseVec_mem_posOrthant (fun k ↦ (ha k).1)
  refine ⟨s_min, hs_min_ort, fun s_diag hs hs_ge ↦ ?_⟩
  intro net'
  obtain ⟨hM'_inv, hMk'_inv⟩ := hthresh s_diag hs hs_ge
  have hZ_no : IsZCompatibleNoConstraint net'.interferenceMatrix := by
    rw [isZCompatibleNoConstraint_iff, net.addSelfInterference_interferenceMatrix hs]
    exact hM'_inv
  have hZ_pc : IsZCompatibleWithConstraint net'.interferenceMatrix net'.noiseVec a := by
    rw [isZCompatibleWithConstraint_iff, net.addSelfInterference_interferenceMatrix hs,
      net.addSelfInterference_noiseVec hs]
    exact hMk'_inv
  have hunc := net'.convex_sinrAndRateRegionNoConstraint_of_isInverseZMatrix
    (isZCompatibleNoConstraint_iff.mp hZ_no)
  have hpc := net'.convex_and_compact_regions_of_isInverseZMatrix hpoly
    (isZCompatibleWithConstraint_iff.mp hZ_pc)
  exact ⟨hZ_no, hZ_pc, hunc.1, hunc.2, hpc.1, hpc.2.1, hpc.2.2.1, hpc.2.2.2.1⟩

end SelfInterference

/-! ### 2. Section IV.B (`sect.Zcompat`): Convexity Certificates from Z-Compatibility -/

section ZCompatibilityCertificates

variable {N K : ℕ}

/-- **Section IV.B (`sect.Zcompat`, `scheduling.tex:695–698`), unconstrained certificate**:
if an `AffineUplinkNetwork N` offers Z-compatible channels without power constraints
(`IsZCompatibleNoConstraint net.interferenceMatrix`), then both unconstrained utility regions
`sinrRegionNoConstraint` and `rateRegionNoConstraint` are convex. -/
theorem AffineUplinkNetwork.convex_regionsNoConstraint_of_isZCompatibleNoConstraint [NeZero N]
    (net : AffineUplinkNetwork N) (hZ : IsZCompatibleNoConstraint net.interferenceMatrix) :
    Convex ℝ (sinrRegionNoConstraint net.toUplinkNetwork.interferenceMap) ∧
      Convex ℝ (rateRegionNoConstraint net.toUplinkNetwork.interferenceMap) :=
  net.convex_sinrAndRateRegionNoConstraint_of_isInverseZMatrix (isZCompatibleNoConstraint_iff.mp hZ)

/-- **Section IV.B (`sect.Zcompat`, `scheduling.tex:695–698`), power-constrained certificate**:
if an `AffineUplinkNetwork N` with polyhedral monotone norm `ν` offers Z-compatible channels with
the power constraint (`IsZCompatibleWithConstraint net.interferenceMatrix net.noiseVec a`), then
all four power-constrained utility sets `sinrRegion`, `rateRegion`, `closure (sinrRegion ...)`, and
`closure (rateRegion ...)` are convex, and both closures are compact. -/
theorem AffineUplinkNetwork.convex_and_compact_regions_of_isZCompatibleWithConstraint
    [NeZero N] [NeZero K] (net : AffineUplinkNetwork N)
    {ν : MonotoneNorm N} {a : Fin K → Fin N → ℝ} (hpoly : IsPolyhedralMonotoneNorm ν K a)
    (hZ : IsZCompatibleWithConstraint net.interferenceMatrix net.noiseVec a) :
    Convex ℝ (sinrRegion (net.toUplinkNetwork.associatedNormMap ν)) ∧
      Convex ℝ (rateRegion (net.toUplinkNetwork.associatedNormMap ν)) ∧
      Convex ℝ (closure (sinrRegion (net.toUplinkNetwork.associatedNormMap ν))) ∧
      Convex ℝ (closure (rateRegion (net.toUplinkNetwork.associatedNormMap ν))) ∧
      IsCompact (closure (sinrRegion (net.toUplinkNetwork.associatedNormMap ν))) ∧
      IsCompact (closure (rateRegion (net.toUplinkNetwork.associatedNormMap ν))) :=
  net.convex_and_compact_regions_of_isInverseZMatrix hpoly (isZCompatibleWithConstraint_iff.mp hZ)

end ZCompatibilityCertificates

/-! ### 3. Section IV.E (`subsect.sum`, `eq.sumrate`): Weighted Sum-Rate Maximization -/

section WeightedSumRateMaximization

variable {N : ℕ}

/-- **Weighted sum-rate objective** $\mathbf{w}^t \mathbf{r} = \sum_{n=1}^N w_n r_n$ (`eq.sumrate`,
`scheduling.tex:733`). -/
def weightedSumRate (w r : Fin N → ℝ) : ℝ :=
  w ⬝ᵥ r

/-- Definitional expansion of `weightedSumRate`. -/
theorem weightedSumRate_def (w r : Fin N → ℝ) : weightedSumRate w r = w ⬝ᵥ r := by rfl

/-- Evaluation of `weightedSumRate`. -/
@[simp, grind =]
theorem weightedSumRate_apply (w r : Fin N → ℝ) : weightedSumRate w r = w ⬝ᵥ r := by rfl

/-- Linearity of `weightedSumRate w` under addition. -/
theorem weightedSumRate_add (w r₁ r₂ : Fin N → ℝ) :
    weightedSumRate w (r₁ + r₂) = weightedSumRate w r₁ + weightedSumRate w r₂ := by
  simp [weightedSumRate, dotProduct_add]

/-- Linearity of `weightedSumRate w` under scalar multiplication. -/
theorem weightedSumRate_smul (w : Fin N → ℝ) (c : ℝ) (r : Fin N → ℝ) :
    weightedSumRate w (c • r) = c * weightedSumRate w r := by
  simp [weightedSumRate, dotProduct_smul, smul_eq_mul]

/-- Concavity of `weightedSumRate w` on any convex set `S`. -/
theorem concaveOn_weightedSumRate {S : Set (Fin N → ℝ)} (hS : Convex ℝ S) (w : Fin N → ℝ) :
    ConcaveOn ℝ S (weightedSumRate w) := by
  refine ⟨hS, fun x _ y _ a b _ _ _ ↦ ?_⟩
  rw [weightedSumRate_add, weightedSumRate_smul, weightedSumRate_smul]
  simp only [smul_eq_mul, le_rfl]

/-- Continuity of `weightedSumRate w`. -/
theorem continuous_weightedSumRate_fn (w : Fin N → ℝ) : Continuous (weightedSumRate w) :=
  continuous_weightedSumRate w

/-- **Global existence of a weighted sum-rate maximizer (`eq.sumrate`, `scheduling.tex:730–736`)**:
for any norm-coupled pair `(T, TNorm, ν)` and any weight vector `w`, `weightedSumRate w` attains its
global maximum over the compact closed rate region `closure (rateRegion TNorm)`. -/
theorem IsNormCoupledPair.exists_isMaxOn_weightedSumRate_closure_rateRegion
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) (w : Fin N → ℝ) :
    ∃ rStar ∈ closure (rateRegion TNorm),
      IsMaxOn (weightedSumRate w) (closure (rateRegion TNorm)) rStar :=
  hPair.isCompact_closure_rateRegion.exists_isMaxOn ⟨0, hPair.zero_mem_closure_rateRegion⟩
    (continuous_weightedSumRate_fn w).continuousOn

/-- Norm-inducing convenience variant of global existence for `eq.sumrate`. -/
theorem IsNormInducing.exists_isMaxOn_weightedSumRate_closure_rateRegion [NeZero N]
    {TNorm : (Fin N → ℝ) → (Fin N → ℝ)} (hNI : IsNormInducing TNorm) (w : Fin N → ℝ) :
    ∃ rStar ∈ closure (rateRegion TNorm),
      IsMaxOn (weightedSumRate w) (closure (rateRegion TNorm)) rStar :=
  hNI.isCompact_closure_rateRegion.exists_isMaxOn hNI.nonempty_closure_rateRegion
    (continuous_weightedSumRate_fn w).continuousOn

/-- **Local-to-global optimality for weighted sum-rate maximization on any convex closed rate
region (`eq.sumrate`, `remark.design`, `scheduling.tex:729–745`)**: whenever
`closure (rateRegion TNorm)` is convex (whether via `IsNormInducing TNorm` or hidden rate-region
convexity as in Remark 5), every local maximizer of `weightedSumRate w` on
`closure (rateRegion TNorm)` is a global maximizer on `closure (rateRegion TNorm)`. -/
theorem isMaxOn_weightedSumRate_of_isLocalMaxOn_of_convex {TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    (hconv : Convex ℝ (closure (rateRegion TNorm))) (w : Fin N → ℝ) {rStar : Fin N → ℝ}
    (hrStar : rStar ∈ closure (rateRegion TNorm))
    (hloc : IsLocalMaxOn (weightedSumRate w) (closure (rateRegion TNorm)) rStar) :
    IsMaxOn (weightedSumRate w) (closure (rateRegion TNorm)) rStar :=
  IsMaxOn.of_isLocalMaxOn_of_concaveOn hrStar hloc (concaveOn_weightedSumRate hconv w)

/-- **Local-to-global optimality for weighted sum-rate maximization (`eq.sumrate`,
`scheduling.tex:729–736`)**: when `TNorm` is norm-inducing (`N ≥ 1`), `closure (rateRegion TNorm)`
is convex, so every local maximizer of `weightedSumRate w` on `closure (rateRegion TNorm)` is a
global maximizer on `closure (rateRegion TNorm)`. -/
theorem IsNormInducing.isMaxOn_weightedSumRate_of_isLocalMaxOn [NeZero N]
    {TNorm : (Fin N → ℝ) → (Fin N → ℝ)} (hNI : IsNormInducing TNorm) (w : Fin N → ℝ)
    {rStar : Fin N → ℝ} (hrStar : rStar ∈ closure (rateRegion TNorm))
    (hloc : IsLocalMaxOn (weightedSumRate w) (closure (rateRegion TNorm)) rStar) :
    IsMaxOn (weightedSumRate w) (closure (rateRegion TNorm)) rStar :=
  isMaxOn_weightedSumRate_of_isLocalMaxOn_of_convex hNI.convex_closure_rateRegion w hrStar hloc

/-- **Weak Pareto optimality of positive weighted sum-rate maximizers (`eq.sumrate`,
`scheduling.tex:730–737`)**: if `w ∈ posOrthant N` and `rStar ∈ closure (rateRegion TNorm) ∩
posOrthant N` maximizes `weightedSumRate w` over `closure (rateRegion TNorm)`, then `rStar` lies on
the weak Pareto boundary of `rateRegion TNorm` and satisfies
`spectralGauge TNorm (expSubOneVec rStar) = 1`. -/
theorem IsNormCoupledPair.isWeakPareto_rateRegion_of_isMaxOn_weightedSumRate [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) {w rStar : Fin N → ℝ} (hw : w ∈ posOrthant N)
    (hrStar_cl : rStar ∈ closure (rateRegion TNorm)) (hrStar_pos : rStar ∈ posOrthant N)
    (hmax : IsMaxOn (weightedSumRate w) (closure (rateRegion TNorm)) rStar) :
    IsWeakPareto (rateRegion TNorm) rStar ∧ spectralGauge TNorm (expSubOneVec rStar) = 1 := by
  have hrStar_mem : rStar ∈ rateRegion TNorm := by
    rw [← hPair.closure_rateRegion_inter_posOrthant]
    exact ⟨hrStar_cl, hrStar_pos⟩
  have hwp : IsWeakPareto (rateRegion TNorm) rStar := by
    rw [isWeakPareto_iff]
    refine ⟨hrStar_mem, fun y hy hadd ↦ ?_⟩
    have hadd_cl : rStar + y ∈ closure (rateRegion TNorm) := subset_closure hadd
    have hle : weightedSumRate w (rStar + y) ≤ weightedSumRate w rStar := hmax hadd_cl
    rw [weightedSumRate_add] at hle
    have hwy_pos : 0 < weightedSumRate w y := by
      rw [weightedSumRate_apply, dotProduct]
      exact Finset.sum_pos (fun i _ ↦ mul_pos (pos_at hw i) (pos_at hy i)) Finset.univ_nonempty
    linarith
  exact ⟨hwp, (hPair.isWeakPareto_rateRegion_iff hrStar_pos).mp hwp⟩

/-- **Induced Minkowski norm boundary equality for positive weighted sum-rate maximizers
(`eq.brp`, `eq.sumrate`, `scheduling.tex:729–737`)**: when `TNorm` is norm-inducing, any positive
maximizer `rStar` of `weightedSumRate w` (`w ∈ posOrthant N`) satisfies
`inducedMinkowskiNorm TNorm hNI (expSubOneVec rStar) = 1`. -/
theorem IsNormInducing.inducedMinkowskiNorm_expSubOneVec_eq_one_of_isMaxOn_weightedSumRate
    [NeZero N] {TNorm : (Fin N → ℝ) → (Fin N → ℝ)} (hNI : IsNormInducing TNorm)
    {w rStar : Fin N → ℝ} (hw : w ∈ posOrthant N)
    (hrStar_cl : rStar ∈ closure (rateRegion TNorm)) (hrStar_pos : rStar ∈ posOrthant N)
    (hmax : IsMaxOn (weightedSumRate w) (closure (rateRegion TNorm)) rStar) :
    IsWeakPareto (rateRegion TNorm) rStar ∧
      inducedMinkowskiNorm TNorm hNI (expSubOneVec rStar) = 1 := by
  obtain ⟨⟨T, ν, hPair⟩, _⟩ := isNormInducing_iff.mp hNI
  obtain ⟨hwp, hg1⟩ := hPair.isWeakPareto_rateRegion_of_isMaxOn_weightedSumRate
    hw hrStar_cl hrStar_pos hmax
  refine ⟨hwp, ?_⟩
  rw [inducedMinkowskiNorm_apply_of_mem_orthant TNorm hNI
    (expSubOneVec_mem_orthant (posOrthant_subset_orthant N hrStar_pos)), hg1]

/-- **Optimal power allocation recovery (`scheduling.tex:737`)**: for any norm-coupled pair
`(T, TNorm, ν)` (`N ≥ 1`) and any positive rate vector
`rStar ∈ closure (rateRegion TNorm) ∩ posOrthant N`, the standard interference mapping
`p ↦ Matrix.diagonal (expSubOneVec rStar) *ᵥ T p` admits a unique fixed point `pStar ∈ orthant N`.
Moreover, `pStar ∈ posOrthant N`, `pStar ∈ powerConstraintSet ν` (`ν pStar ≤ 1`), and
`ν pStar = 1` if and only if `rStar` lies on the weak Pareto boundary of `rateRegion TNorm`. -/
theorem IsNormCoupledPair.existsUnique_optimalPower_of_mem_closure_rateRegion [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) {rStar : Fin N → ℝ}
    (hrStar_cl : rStar ∈ closure (rateRegion TNorm)) (hrStar_pos : rStar ∈ posOrthant N) :
    (∃! pStar, pStar ∈ orthant N ∧ Matrix.diagonal (expSubOneVec rStar) *ᵥ T pStar = pStar) ∧
      ∀ pStar ∈ orthant N, Matrix.diagonal (expSubOneVec rStar) *ᵥ T pStar = pStar →
        pStar ∈ posOrthant N ∧ pStar ∈ powerConstraintSet ν ∧
          (IsWeakPareto (rateRegion TNorm) rStar ↔ ν pStar = 1) := by
  have hrStar_mem : rStar ∈ rateRegion TNorm := by
    rw [← hPair.closure_rateRegion_inter_posOrthant]
    exact ⟨hrStar_cl, hrStar_pos⟩
  have hs_pos : expSubOneVec rStar ∈ posOrthant N := expSubOneVec_mem_posOrthant hrStar_pos
  obtain ⟨huniq, hprops⟩ := hPair.existsUnique_fixedPoint_of_spectralGauge_le_one hs_pos
    (mem_rateRegion_iff.mp hrStar_mem).2
  refine ⟨huniq, fun pStar hp_ort hfp ↦ ?_⟩
  obtain ⟨hp_pos, hp_pcs⟩ := hprops pStar hp_ort hfp
  exact ⟨hp_pos, hp_pcs, hPair.isWeakPareto_rateRegion_iff_norm_eq_one hrStar_pos hp_pcs hfp⟩

/-- **Combined optimal power recovery at a positive weighted sum-rate maximizer
(`scheduling.tex:730–737`)**: if `w ∈ posOrthant N` and
`rStar ∈ closure (rateRegion TNorm) ∩ posOrthant N` maximizes `weightedSumRate w`, then the unique
fixed point `pStar ∈ orthant N` of `p ↦ Matrix.diagonal (expSubOneVec rStar) *ᵥ T p` satisfies
`pStar ∈ posOrthant N`, `pStar ∈ powerConstraintSet ν`, and full power-budget utilization
`ν pStar = 1`. -/
theorem IsNormCoupledPair.existsUnique_optimalPower_of_isMaxOn_weightedSumRate [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) {w rStar : Fin N → ℝ} (hw : w ∈ posOrthant N)
    (hrStar_cl : rStar ∈ closure (rateRegion TNorm)) (hrStar_pos : rStar ∈ posOrthant N)
    (hmax : IsMaxOn (weightedSumRate w) (closure (rateRegion TNorm)) rStar) :
    (∃! pStar, pStar ∈ orthant N ∧ Matrix.diagonal (expSubOneVec rStar) *ᵥ T pStar = pStar) ∧
      ∀ pStar ∈ orthant N, Matrix.diagonal (expSubOneVec rStar) *ᵥ T pStar = pStar →
        pStar ∈ posOrthant N ∧ pStar ∈ powerConstraintSet ν ∧ ν pStar = 1 := by
  obtain ⟨huniq, hprops⟩ :=
    hPair.existsUnique_optimalPower_of_mem_closure_rateRegion hrStar_cl hrStar_pos
  obtain ⟨hwp, _⟩ :=
    hPair.isWeakPareto_rateRegion_of_isMaxOn_weightedSumRate hw hrStar_cl hrStar_pos hmax
  refine ⟨huniq, fun pStar hp_ort hfp ↦ ?_⟩
  obtain ⟨hp_pos, hp_pcs, hiff⟩ := hprops pStar hp_ort hfp
  exact ⟨hp_pos, hp_pcs, hiff.mp hwp⟩

end WeightedSumRateMaximization

/-! ### 4. Remark 7 (`remark.design`): Hidden Convexity of `closure (rateRegion TNorm)` -/

section RemarkHiddenConvexity

/-- The `2 × 2` symmetric nonnegative matrix $M = \begin{bmatrix} 3/4 & 1 \\ 1 & 3/4 \end{bmatrix}$
exhibiting hidden convexity of `closure (rateRegion TNorm)` despite nonconvexity of both
`closure (sinrRegion TNorm)` and `spectralGauge TNorm` (`remark.design`, `scheduling.tex:742–745`).
-/
noncomputable def hiddenConvexityMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 / 4 : ℝ), 1], ![1, 3 / 4]]

/-- Definitional expansion of `hiddenConvexityMatrix`. -/
theorem hiddenConvexityMatrix_def :
    hiddenConvexityMatrix = Matrix.of ![![(3 / 4 : ℝ), 1], ![1, 3 / 4]] := by rfl

/-- Base affine interference matrix $M_1 = \begin{bmatrix} 1/4 & 1/2 \\ 1/2 & 1/4 \end{bmatrix}$
satisfying $M_1 + u \mathbf{1}^t = M$ for `u = ![1/2, 1/2]`. -/
noncomputable def hiddenConvexityBaseMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 4 : ℝ), 1 / 2], ![1 / 2, 1 / 4]]

/-- Definitional expansion of `hiddenConvexityBaseMatrix`. -/
theorem hiddenConvexityBaseMatrix_def :
    hiddenConvexityBaseMatrix = Matrix.of ![![(1 / 4 : ℝ), 1 / 2], ![1 / 2, 1 / 4]] := by rfl

/-- Positive noise vector $u = [1/2, 1/2]^t$ for the Remark 7 affine uplink example. -/
noncomputable def hiddenConvexityNoiseVec : Fin 2 → ℝ :=
  ![(1 / 2 : ℝ), 1 / 2]

/-- Definitional expansion of `hiddenConvexityNoiseVec`. -/
theorem hiddenConvexityNoiseVec_def :
    hiddenConvexityNoiseVec = ![(1 / 2 : ℝ), 1 / 2] := by rfl

/-- Standard $\ell_1$ monotone norm `ν x = |x 0| + |x 1|` on `Fin 2 → ℝ`. -/
def hiddenConvexityNorm : MonotoneNorm 2 :=
  weightedL1Norm (mem_posOrthant_iff.mpr fun _ ↦ zero_lt_one)

/-- Evaluation of `hiddenConvexityNorm` as `|x 0| + |x 1|`. -/
@[simp]
theorem hiddenConvexityNorm_apply (x : Fin 2 → ℝ) :
    hiddenConvexityNorm x = |x 0| + |x 1| := by
  simp [hiddenConvexityNorm, weightedL1Norm_apply, Fin.sum_univ_two]

/-- Affine standard interference mapping `T p = M₁ *ᵥ p + u` for the Remark 7 example. -/
noncomputable def hiddenConvexityInterferenceMap (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  hiddenConvexityBaseMatrix *ᵥ p + hiddenConvexityNoiseVec

/-- Associated general interference mapping `TNorm p = M₁ *ᵥ p + ν p • u` for the Remark 7
example. -/
noncomputable def hiddenConvexityNormMap (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  hiddenConvexityBaseMatrix *ᵥ p + hiddenConvexityNorm p • hiddenConvexityNoiseVec

/-- Entrywise nonnegativity of `hiddenConvexityBaseMatrix`. -/
theorem hiddenConvexityBaseMatrix_nonneg (i j : Fin 2) :
    0 ≤ hiddenConvexityBaseMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [hiddenConvexityBaseMatrix]

/-- Entrywise nonnegativity of `hiddenConvexityMatrix`. -/
theorem hiddenConvexityMatrix_nonneg (i j : Fin 2) :
    0 ≤ hiddenConvexityMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [hiddenConvexityMatrix]

/-- `hiddenConvexityNoiseVec` lies in `posOrthant 2`. -/
theorem hiddenConvexityNoiseVec_mem_posOrthant : hiddenConvexityNoiseVec ∈ posOrthant 2 :=
  mk_pos fun i ↦ by fin_cases i <;> norm_num [hiddenConvexityNoiseVec]

/-- `(hiddenConvexityInterferenceMap, hiddenConvexityNormMap, hiddenConvexityNorm)` is a
norm-coupled pair (`IsNormCoupledPair`). -/
theorem isNormCoupledPair_hiddenConvexity :
    IsNormCoupledPair hiddenConvexityInterferenceMap hiddenConvexityNormMap hiddenConvexityNorm :=
  isNormCoupledPair_affine hiddenConvexityBaseMatrix_nonneg hiddenConvexityNoiseVec_mem_posOrthant
    hiddenConvexityNorm

/-- On `orthant 2`, `hiddenConvexityNormMap` agrees identically with the linear map
`p ↦ hiddenConvexityMatrix *ᵥ p`. -/
theorem hiddenConvexityNormMap_eq_mulVec {p : Fin 2 → ℝ} (hp : p ∈ orthant 2) :
    hiddenConvexityNormMap p = hiddenConvexityMatrix *ᵥ p := by
  have hp0 : 0 ≤ p 0 := ort_at hp 0
  have hp1 : 0 ≤ p 1 := ort_at hp 1
  ext i
  fin_cases i <;>
    simp [hiddenConvexityNormMap, hiddenConvexityBaseMatrix, hiddenConvexityNoiseVec,
      hiddenConvexityMatrix, hiddenConvexityNorm_apply, abs_of_nonneg hp0, abs_of_nonneg hp1,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- On `orthant 2`, `spectralGauge hiddenConvexityNormMap s` equals
`Matrix.perronRoot (Matrix.diagonal s * hiddenConvexityMatrix)`. -/
theorem spectralGauge_hiddenConvexityNormMap_eq {s : Fin 2 → ℝ} (hs : s ∈ orthant 2) :
    spectralGauge hiddenConvexityNormMap s =
      Matrix.perronRoot (Matrix.diagonal s * hiddenConvexityMatrix) := by
  rw [spectralGauge_congr_orthant (fun _ hp ↦ hiddenConvexityNormMap_eq_mulVec hp) s]
  exact spectralGauge_mulVec hiddenConvexityMatrix_nonneg hs

/-- Exact polynomial sublevel characterization of `spectralGauge hiddenConvexityNormMap` on
`orthant 2`:
$$\rho(\mathrm{diag}(s) M) \le 1 \iff \tfrac{3}{4}(s_0 + s_1) + \tfrac{7}{16} s_0 s_1 \le 1,$$
proved directly via the `2 × 2` small-gain TFAE (`Matrix.tfae_perronRoot_lt` and
`Matrix.isNonsingularMMatrix_finTwo_tfae`). -/
theorem hiddenConvexityNormMap_spectralGauge_le_one_iff {s : Fin 2 → ℝ} (hs : s ∈ orthant 2) :
    spectralGauge hiddenConvexityNormMap s ≤ 1 ↔
      (3 / 4 : ℝ) * (s 0 + s 1) + (7 / 16 : ℝ) * s 0 * s 1 ≤ 1 := by
  rw [spectralGauge_hiddenConvexityNormMap_eq hs]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal s * hiddenConvexityMatrix
  have hs0 : 0 ≤ s 0 := ort_at hs 0
  have hs1 : 0 ≤ s 1 := ort_at hs 1
  have hA_nn : A.IsEntrywiseNonneg :=
    Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ by
      dsimp only [A]
      rw [Matrix.diagonal_mul]
      exact mul_nonneg (ort_at hs i) (hiddenConvexityMatrix_nonneg i j)
  have hZ : ∀ γ : ℝ, (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).IsZMatrix := fun γ ↦ by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, zero_sub,
      neg_nonpos]
    exact hA_nn.apply i j
  have hC00 : ∀ γ : ℝ, (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A) 0 0 = γ - (3 / 4 : ℝ) * s 0 :=
    fun γ ↦ by simp [A, hiddenConvexityMatrix, Matrix.diagonal_mul, mul_comm]
  have hC11 : ∀ γ : ℝ, (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A) 1 1 = γ - (3 / 4 : ℝ) * s 1 :=
    fun γ ↦ by simp [A, hiddenConvexityMatrix, Matrix.diagonal_mul, mul_comm]
  have hCdet : ∀ γ : ℝ, (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).det =
      γ ^ 2 - (3 / 4 : ℝ) * (s 0 + s 1) * γ - (7 / 16 : ℝ) * s 0 * s 1 := fun γ ↦ by
    rw [Matrix.det_fin_two]
    simp [A, hiddenConvexityMatrix, Matrix.diagonal_mul]
    ring
  have hlt_iff : ∀ γ : ℝ, 0 < γ →
      (Matrix.perronRoot A < γ ↔
        0 < γ - (3 / 4 : ℝ) * s 0 ∧
          0 < γ - (3 / 4 : ℝ) * s 1 ∧
          0 < γ ^ 2 - (3 / 4 : ℝ) * (s 0 + s 1) * γ - (7 / 16 : ℝ) * s 0 * s 1) := fun γ hγ ↦ by
    have h1 : Matrix.perronRoot A < γ ↔
        (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).IsNonsingularMMatrix :=
      (Matrix.tfae_perronRoot_lt hA_nn hγ).out 1 2
    have h2 : (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).IsNonsingularMMatrix ↔
        0 < (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A) 0 0 ∧
          0 < (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A) 1 1 ∧
          0 < (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).det :=
      (Matrix.isNonsingularMMatrix_finTwo_tfae (hZ γ)).out 1 2
    rw [h1, h2, hC00 γ, hC11 γ, hCdet γ]
  constructor
  · intro hρ
    by_contra hgt
    push Not at hgt
    set δ : ℝ := (3 / 4 : ℝ) * (s 0 + s 1) + (7 / 16 : ℝ) * s 0 * s 1 - 1
    have hδ_pos : 0 < δ := sub_pos.mpr hgt
    -- Choose `ε > 0` small enough that `(1 + ε)^2 - (3/4)(s 0 + s 1)(1 + ε) - (7/16) s 0 s 1 ≤ 0`.
    let ε : ℝ := min (1 / 2) (δ / (3 + (3 / 4 : ℝ) * (s 0 + s 1)))
    have hdenom_pos : 0 < 3 + (3 / 4 : ℝ) * (s 0 + s 1) := by linarith
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ_pos hdenom_pos)
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_le_frac : ε ≤ δ / (3 + (3 / 4 : ℝ) * (s 0 + s 1)) := min_le_right _ _
    have hε_mul : ε * (3 + (3 / 4 : ℝ) * (s 0 + s 1)) ≤ δ :=
      (le_div_iff₀ hdenom_pos).mp hε_le_frac
    have hγ_pos : 0 < 1 + ε := by linarith
    have hρ_lt : Matrix.perronRoot A < 1 + ε := by linarith
    have hdet_pos := ((hlt_iff (1 + ε) hγ_pos).mp hρ_lt).2.2
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    have hcomb :
        (1 + ε) ^ 2 - (3 / 4 : ℝ) * (s 0 + s 1) * (1 + ε) - (7 / 16 : ℝ) * s 0 * s 1 =
          ε ^ 2 + 2 * ε - (3 / 4 : ℝ) * (s 0 + s 1) * ε - δ := by
      dsimp only [δ]; ring
    rw [hcomb] at hdet_pos
    nlinarith
  · intro hpoly_le
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hγ_pos : 0 < 1 + ε := by linarith
    refine ((hlt_iff (1 + ε) hγ_pos).mpr ⟨?_, ?_, ?_⟩).le
    · nlinarith
    · nlinarith
    · have hprod_nn : 0 ≤ s 0 * s 1 := mul_nonneg hs0 hs1
      have hlin_le : (3 / 4 : ℝ) * (s 0 + s 1) ≤ 1 := by nlinarith
      nlinarith

/-- Explicit SINR boundary point `![4 / 3, 0] ∈ closure (sinrRegion hiddenConvexityNormMap)`. -/
theorem leftBoundaryPoint_mem_closure_sinrRegion_hiddenConvexity :
    ![(4 / 3 : ℝ), 0] ∈ closure (sinrRegion hiddenConvexityNormMap) := by
  rw [isNormCoupledPair_hiddenConvexity.closure_sinrRegion_eq_coneUnitBall, mem_coneUnitBall_iff]
  have hort : ![(4 / 3 : ℝ), 0] ∈ orthant 2 := mk_ort fun i ↦ by fin_cases i <;> norm_num
  refine ⟨hort, (hiddenConvexityNormMap_spectralGauge_le_one_iff hort).mpr ?_⟩
  norm_num

/-- Explicit SINR boundary point `![0, 4 / 3] ∈ closure (sinrRegion hiddenConvexityNormMap)`. -/
theorem rightBoundaryPoint_mem_closure_sinrRegion_hiddenConvexity :
    ![(0 : ℝ), 4 / 3] ∈ closure (sinrRegion hiddenConvexityNormMap) := by
  rw [isNormCoupledPair_hiddenConvexity.closure_sinrRegion_eq_coneUnitBall, mem_coneUnitBall_iff]
  have hort : ![(0 : ℝ), 4 / 3] ∈ orthant 2 := mk_ort fun i ↦ by fin_cases i <;> norm_num
  refine ⟨hort, (hiddenConvexityNormMap_spectralGauge_le_one_iff hort).mpr ?_⟩
  norm_num

/-- The midpoint `![2 / 3, 2 / 3]` has `1 < spectralGauge hiddenConvexityNormMap ![2 / 3, 2 / 3]`,
hence lies outside `closure (sinrRegion hiddenConvexityNormMap)`. -/
theorem one_lt_spectralGauge_hiddenConvexityNormMap_midpoint :
    1 < spectralGauge hiddenConvexityNormMap ![(2 / 3 : ℝ), 2 / 3] := by
  have hort : ![(2 / 3 : ℝ), 2 / 3] ∈ orthant 2 := mk_ort fun i ↦ by fin_cases i <;> norm_num
  by_contra hle
  push Not at hle
  have hpoly := (hiddenConvexityNormMap_spectralGauge_le_one_iff hort).mp hle
  norm_num at hpoly

/-- **Nonconvexity of `closure (sinrRegion hiddenConvexityNormMap)` (`remark.design`,
`scheduling.tex:744`)**: the midpoint `![2/3, 2/3]` of `![4/3, 0]` and `![0, 4/3]` violates the
unit sublevel condition. -/
theorem not_convex_closure_sinrRegion_hiddenConvexityNormMap :
    ¬ Convex ℝ (closure (sinrRegion hiddenConvexityNormMap)) := by
  intro hconv
  have hmid_mem :
      (1 / 2 : ℝ) • ![(4 / 3 : ℝ), 0] + (1 / 2 : ℝ) • ![(0 : ℝ), 4 / 3] ∈
        closure (sinrRegion hiddenConvexityNormMap) :=
    hconv leftBoundaryPoint_mem_closure_sinrRegion_hiddenConvexity
      rightBoundaryPoint_mem_closure_sinrRegion_hiddenConvexity
      (by norm_num) (by norm_num) (by norm_num)
  have hmid_eq :
      (1 / 2 : ℝ) • ![(4 / 3 : ℝ), 0] + (1 / 2 : ℝ) • ![(0 : ℝ), 4 / 3] =
        ![(2 / 3 : ℝ), 2 / 3] := by
    ext i; fin_cases i <;> norm_num
  rw [hmid_eq, isNormCoupledPair_hiddenConvexity.closure_sinrRegion_eq_coneUnitBall,
    mem_coneUnitBall_iff] at hmid_mem
  exact one_lt_spectralGauge_hiddenConvexityNormMap_midpoint.not_ge hmid_mem.2

/-- **Nonconvexity of `spectralGauge hiddenConvexityNormMap` on `posOrthant 2` (`remark.design`,
`scheduling.tex:744`)**. -/
theorem not_convexOn_posOrthant_spectralGauge_hiddenConvexityNormMap :
    ¬ ConvexOn ℝ (posOrthant 2) (spectralGauge hiddenConvexityNormMap) := by
  intro hconv
  have hNI : IsNormInducing hiddenConvexityNormMap :=
    isNormCoupledPair_hiddenConvexity.isNormInducing hconv
  exact not_convex_closure_sinrRegion_hiddenConvexityNormMap hNI.convex_closure_sinrRegion

/-- **`hiddenConvexityNormMap` is not norm-inducing (`remark.design`,
`scheduling.tex:739–745`)**. -/
theorem not_isNormInducing_hiddenConvexityNormMap :
    ¬ IsNormInducing hiddenConvexityNormMap :=
  fun hNI ↦ not_convexOn_posOrthant_spectralGauge_hiddenConvexityNormMap hNI.convexOn_posOrthant

/-- **Hidden convexity of `closure (rateRegion hiddenConvexityNormMap)` (`remark.design`,
`scheduling.tex:742–745`)**: substituting $s_i = e^{r_i} - 1$ turns the nonconvex SINR sublevel
inequality $\frac{3}{4}(s_0 + s_1) + \frac{7}{16} s_0 s_1 \le 1$ into the convex exponential
sublevel inequality
$\frac{7}{16} e^{r_0 + r_1} + \frac{5}{16}(e^{r_0} + e^{r_1}) \le \frac{33}{16}$,
so `closure (rateRegion hiddenConvexityNormMap)` is convex. -/
theorem convex_closure_rateRegion_hiddenConvexityNormMap :
    Convex ℝ (closure (rateRegion hiddenConvexityNormMap)) := by
  let f : (Fin 2 → ℝ) → ℝ := fun r ↦
    (7 / 16 : ℝ) * Real.exp (r 0 + r 1) + (5 / 16 : ℝ) * (Real.exp (r 0) + Real.exp (r 1))
  have hcl_eq : closure (rateRegion hiddenConvexityNormMap) =
      {r ∈ orthant 2 | f r ≤ 33 / 16} := by
    rw [isNormCoupledPair_hiddenConvexity.closure_rateRegion_eq]
    ext r
    simp only [mem_sep_iff]
    refine and_congr_right fun hr ↦ ?_
    rw [hiddenConvexityNormMap_spectralGauge_le_one_iff (expSubOneVec_mem_orthant hr)]
    simp only [f, expSubOneVec_apply, Real.exp_add]
    constructor <;> intro h <;> linarith
  have hf_conv : ConvexOn ℝ (orthant 2) f := by
    refine ⟨convex_orthant 2, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h01 : Real.exp ((a • x + b • y) 0 + (a • x + b • y) 1) ≤
        a * Real.exp (x 0 + x 1) + b * Real.exp (y 0 + y 1) := by
      have harg : (a • x + b • y) 0 + (a • x + b • y) 1 = a * (x 0 + x 1) + b * (y 0 + y 1) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [harg]
      simpa [smul_eq_mul] using convexOn_exp.2 (mem_univ (x 0 + x 1)) (mem_univ (y 0 + y 1))
        ha hb hab
    have h0 : Real.exp ((a • x + b • y) 0) ≤ a * Real.exp (x 0) + b * Real.exp (y 0) := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        convexOn_exp.2 (mem_univ (x 0)) (mem_univ (y 0)) ha hb hab
    have h1 : Real.exp ((a • x + b • y) 1) ≤ a * Real.exp (x 1) + b * Real.exp (y 1) := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        convexOn_exp.2 (mem_univ (x 1)) (mem_univ (y 1)) ha hb hab
    dsimp only [f]
    simp only [smul_eq_mul]
    nlinarith
  rw [hcl_eq]
  exact hf_conv.convex_le (33 / 16)

/-- **Remark 7 (`remark.design`, existential separation theorem, `scheduling.tex:739–745`)**:
norm-inducingness (`IsNormInducing`) is sufficient (Proposition 6) but **not necessary** for
convexity of `closure (rateRegion TNorm)` — there exists a concrete `2`-user norm-coupled affine
pair `(T, TNorm, ν)` for which `closure (rateRegion TNorm)` is compact and convex, while neither
`closure (sinrRegion TNorm)` nor `spectralGauge TNorm` on `posOrthant 2` is convex (and `TNorm` is
not norm-inducing). -/
theorem exists_normCoupledPair_convex_closure_rateRegion_not_convex_sinrRegion :
    ∃ (T TNorm : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ν : MonotoneNorm 2),
      IsNormCoupledPair T TNorm ν ∧
        IsCompact (closure (rateRegion TNorm)) ∧
        Convex ℝ (closure (rateRegion TNorm)) ∧
        ¬ Convex ℝ (closure (sinrRegion TNorm)) ∧
        ¬ ConvexOn ℝ (posOrthant 2) (spectralGauge TNorm) ∧
        ¬ IsNormInducing TNorm :=
  ⟨hiddenConvexityInterferenceMap, hiddenConvexityNormMap, hiddenConvexityNorm,
    isNormCoupledPair_hiddenConvexity,
    isNormCoupledPair_hiddenConvexity.isCompact_closure_rateRegion,
    convex_closure_rateRegion_hiddenConvexityNormMap,
    not_convex_closure_sinrRegion_hiddenConvexityNormMap,
    not_convexOn_posOrthant_spectralGauge_hiddenConvexityNormMap,
    not_isNormInducing_hiddenConvexityNormMap⟩

/-- **`AffineUplinkNetwork` realization of Remark 7 (`remark.design`, `scheduling.tex:742–745`)**:
there exists a `2`-user `AffineUplinkNetwork` and a polyhedral monotone norm `ν` such that
`closure (rateRegion (net.toUplinkNetwork.associatedNormMap ν))` is compact and convex (so every
local maximizer of `weightedSumRate w` is a global maximizer), while
`closure (sinrRegion (net.toUplinkNetwork.associatedNormMap ν))` is not convex and
`net.toUplinkNetwork.associatedNormMap ν` is not norm-inducing. -/
theorem exists_affineUplinkNetwork_hidden_convex_closure_rateRegion :
    ∃ (net : AffineUplinkNetwork 2) (ν : MonotoneNorm 2),
      IsCompact (closure (rateRegion (net.toUplinkNetwork.associatedNormMap ν))) ∧
        Convex ℝ (closure (rateRegion (net.toUplinkNetwork.associatedNormMap ν))) ∧
        ¬ Convex ℝ (closure (sinrRegion (net.toUplinkNetwork.associatedNormMap ν))) ∧
        ¬ ConvexOn ℝ (posOrthant 2) (spectralGauge (net.toUplinkNetwork.associatedNormMap ν)) ∧
        ¬ IsNormInducing (net.toUplinkNetwork.associatedNormMap ν) := by
  let net : AffineUplinkNetwork 2 :=
    { signalGain := ![1, 1]
      signalGain_mem_posOrthant := mk_pos fun i ↦ by fin_cases i <;> norm_num
      crossCoupling := hiddenConvexityBaseMatrixᵀ
      crossCoupling_nonneg := fun i j ↦ hiddenConvexityBaseMatrix_nonneg j i
      noisePower := hiddenConvexityNoiseVec
      noisePower_mem_posOrthant := hiddenConvexityNoiseVec_mem_posOrthant }
  have hM : net.interferenceMatrix = hiddenConvexityBaseMatrix := by
    ext i j
    rw [AffineUplinkNetwork.interferenceMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [net]
  have hu : net.noiseVec = hiddenConvexityNoiseVec := by
    ext i
    rw [AffineUplinkNetwork.noiseVec_apply]
    fin_cases i <;> simp [net]
  have hmap :
      net.toUplinkNetwork.associatedNormMap hiddenConvexityNorm = hiddenConvexityNormMap := by
    ext p i
    rw [net.associatedNormMap_eq hiddenConvexityNorm p, hM, hu]
    rfl
  refine ⟨net, hiddenConvexityNorm, ?_⟩
  rw [hmap]
  exact ⟨isNormCoupledPair_hiddenConvexity.isCompact_closure_rateRegion,
    convex_closure_rateRegion_hiddenConvexityNormMap,
    not_convex_closure_sinrRegion_hiddenConvexityNormMap,
    not_convexOn_posOrthant_spectralGauge_hiddenConvexityNormMap,
    not_isNormInducing_hiddenConvexityNormMap⟩

end RemarkHiddenConvexity

/-! ### Section I.A: Weighted Max-Min Fairness and Time Sharing (`eq.maxmin`, `fig.maxmin`) -/

section WeightedMaxMinAndTimeSharing

/-- Weighted min-utility objective $\min_{n \in \mathcal{N}} \omega_n u_n$ (`eq.maxmin`,
`scheduling.tex:106–111`). -/
noncomputable def weightedMaxMinUtility {N : ℕ} [NeZero N] (ω u : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun n ↦ ω n * u n)

/-- Explicit definition of `weightedMaxMinUtility`. -/
theorem weightedMaxMinUtility_def {N : ℕ} [NeZero N] (ω u : Fin N → ℝ) :
    weightedMaxMinUtility ω u = Finset.univ.inf' Finset.univ_nonempty (fun n ↦ ω n * u n) := by
  rfl

/-- **Nonlinear Weighted Max-Min Fairness via Conditional Eigenpairs (`eq.utility`, `eq.maxmin`,
`scheduling.tex:97–111`)**: for any standard interference mapping `T`, monotone norm `ν`, and
positive priority vector `ω ∈ posOrthant N`, the Krause conditional eigenpair `(p⋆, λ⋆)` of
`p ↦ diagonal ω⁻¹ *ᵥ T p` lies on the unit boundary `ν p⋆ = 1` of `powerConstraintSet ν`, achieves
equal weighted utility `ω n * (p⋆ n / T p⋆ n) = λ⋆⁻¹` across all users, and maximizes
`weightedMaxMinUtility ω (fun n ↦ p n / T p n)` over all `p ∈ powerConstraintSet ν`. -/
theorem IsStandardInterference.weightedMaxMin_eq_inv_conditionalEigenvalue {N : ℕ} [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T)
    (ν : MonotoneNorm N) {ω : Fin N → ℝ} (hω : ω ∈ posOrthant N) :
    let hω_inv : ω⁻¹ ∈ posOrthant N :=
      mem_posOrthant_iff.mpr fun i ↦ inv_pos.mpr (mem_posOrthant_iff.mp hω i)
    let hTω := hT.diagonal_mul hω_inv
    let pStar := hTω.conditionalEigenvector ν
    let lamStar := hTω.conditionalEigenvalue ν
    pStar ∈ powerConstraintSet ν ∧ ν pStar = 1 ∧ 0 < lamStar ∧
      (∀ n : Fin N, ω n * (pStar n / T pStar n) = lamStar⁻¹) ∧
      weightedMaxMinUtility ω (fun n ↦ pStar n / T pStar n) = lamStar⁻¹ ∧
      ∀ p ∈ powerConstraintSet ν,
        weightedMaxMinUtility ω (fun n ↦ p n / T p n) ≤ lamStar⁻¹ := by
  intro hω_inv hTω pStar lamStar
  have hp_pos : pStar ∈ posOrthant N := hTω.conditionalEigenvector_mem_posOrthant ν
  have hp_ort : pStar ∈ orthant N := hTω.conditionalEigenvector_mem_orthant ν
  have hnorm : ν pStar = 1 := hTω.norm_conditionalEigenvector ν
  have hlam_pos : 0 < lamStar := hTω.conditionalEigenvalue_pos ν
  have hmap : Matrix.diagonal ω⁻¹ *ᵥ T pStar = lamStar • pStar :=
    hTω.map_conditionalEigenvector ν
  have hcoord : ∀ n : Fin N, ω n * (pStar n / T pStar n) = lamStar⁻¹ := by
    intro n
    have hwn : 0 < ω n := pos_at hω n
    have hn := congr_fun hmap n
    rw [Matrix.mulVec_diagonal, Pi.inv_apply, Pi.smul_apply, smul_eq_mul] at hn
    have h1 : T pStar n = ω n * (lamStar * pStar n) := by
      calc T pStar n = ω n * ((ω n)⁻¹ * T pStar n) := by field_simp [hwn.ne']
        _ = ω n * (lamStar * pStar n) := by rw [hn]
    rw [h1]
    field_simp [hwn.ne', hlam_pos.ne', (pos_at hp_pos n).ne']
  have hval : weightedMaxMinUtility ω (fun n ↦ pStar n / T pStar n) = lamStar⁻¹ := by
    rw [weightedMaxMinUtility_def]
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (hcoord 0)
    · exact (Finset.le_inf'_iff _ _).mpr fun n _ ↦ (hcoord n).symm.le
  refine ⟨mem_powerConstraintSet_iff.mpr ⟨hp_ort, hnorm.le⟩, hnorm, hlam_pos, hcoord, hval, ?_⟩
  intro p hp
  rcases mem_powerConstraintSet_iff.mp hp with ⟨hp_ort', hp_le⟩
  by_contra hlt
  push Not at hlt
  set γ := weightedMaxMinUtility ω (fun n ↦ p n / T p n)
  have hγ_pos : 0 < γ := (inv_pos.mpr hlam_pos).trans hlt
  have hγ_le : ∀ n : Fin N, γ ≤ ω n * (p n / T p n) := fun n ↦
    Finset.inf'_le _ (Finset.mem_univ n)
  have hp_pos' : ∀ n : Fin N, 0 < p n := by
    intro n
    by_contra hnp
    push Not at hnp
    have hp0 : p n = 0 := le_antisymm hnp (ort_at hp_ort' n)
    have hle0 := hγ_le n
    simp [hp0] at hle0
    linarith
  have hineq : ∀ n : Fin N, γ * ((ω n)⁻¹ * T p n) ≤ p n := by
    intro n
    have hTn : 0 < T p n := pos_at (hT.mem_posOrthant hp_ort') n
    have hwn : 0 < ω n := pos_at hω n
    have h1 : γ * T p n ≤ ω n * p n :=
      (le_div_iff₀ hTn).mp (by linarith [hγ_le n, mul_div_assoc (ω n) (p n) (T p n)])
    calc γ * ((ω n)⁻¹ * T p n) = (ω n)⁻¹ * (γ * T p n) := by ring
      _ ≤ (ω n)⁻¹ * (ω n * p n) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hwn.le)
      _ = p n := inv_mul_cancel_left₀ hwn.ne' (p n)
  obtain ⟨i₀, _, hi₀_eq⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun n ↦ p n / pStar n)
  set c := Finset.univ.inf' Finset.univ_nonempty (fun n ↦ p n / pStar n)
  have hc_pos : 0 < c := by
    rw [hi₀_eq]
    exact div_pos (hp_pos' i₀) (pos_at hp_pos i₀)
  have hc_le_vec : c • pStar ≤ p := by
    intro n
    have hcn : c ≤ p n / pStar n := Finset.inf'_le _ (Finset.mem_univ n)
    exact (le_div_iff₀ (pos_at hp_pos n)).mp hcn
  have hc_ort : c • pStar ∈ orthant N :=
    mk_ort fun n ↦ mul_nonneg hc_pos.le (ort_at hp_ort n)
  have hc_le_one : c ≤ 1 := by
    have h1 : ν (c • pStar) ≤ ν p := ν.mono hc_ort hp_ort' hc_le_vec
    rw [ν.smul, abs_of_pos hc_pos, hnorm, mul_one] at h1
    exact h1.trans hp_le
  have hsub : c * (lamStar * pStar i₀) ≤ (Matrix.diagonal ω⁻¹ *ᵥ T p) i₀ := by
    have hmono : (Matrix.diagonal ω⁻¹ *ᵥ T (c • pStar)) i₀ ≤
        (Matrix.diagonal ω⁻¹ *ᵥ T p) i₀ :=
      hTω.mono hc_ort hp_ort' hc_le_vec i₀
    rcases lt_or_eq_of_le hc_le_one with hc_lt | hc_eq
    · have hinv_gt : 1 < c⁻¹ := one_lt_inv₀ hc_pos |>.mpr hc_lt
      have hsc := hTω.scalable hc_ort hinv_gt i₀
      rw [inv_smul_smul₀ hc_pos.ne', hmap] at hsc
      simp only [Pi.smul_apply, smul_eq_mul] at hsc
      have hsc' : c * (lamStar * pStar i₀) < (Matrix.diagonal ω⁻¹ *ᵥ T (c • pStar)) i₀ := by
        have := mul_lt_mul_of_pos_left hsc hc_pos
        rw [mul_inv_cancel_left₀ hc_pos.ne'] at this
        linarith
      exact hsc'.le.trans hmono
    · rw [hc_eq] at hmono ⊢
      simpa only [one_smul, one_mul, hmap, Pi.smul_apply, smul_eq_mul] using hmono
  have hpi₀ : p i₀ = c * pStar i₀ :=
    (div_eq_iff (pos_at hp_pos i₀).ne').mp hi₀_eq.symm
  have hstep : γ * (c * (lamStar * pStar i₀)) ≤ c * pStar i₀ := by
    calc γ * (c * (lamStar * pStar i₀))
        ≤ γ * (Matrix.diagonal ω⁻¹ *ᵥ T p) i₀ :=
          mul_le_mul_of_nonneg_left hsub hγ_pos.le
      _ = γ * ((ω i₀)⁻¹ * T p i₀) := by rw [Matrix.mulVec_diagonal, Pi.inv_apply]
      _ ≤ p i₀ := hineq i₀
      _ = c * pStar i₀ := hpi₀
  have hpos_prod : 0 < c * pStar i₀ := mul_pos hc_pos (pos_at hp_pos i₀)
  have hγ_lam : γ * lamStar ≤ 1 := by
    nlinarith
  have : 1 < γ * lamStar := (inv_lt_iff_one_lt_mul₀ hlam_pos).mp hlt
  linarith

/-- **Time Sharing Preserves Convex Utility Regions (`scheduling.tex:114–116`)**: for any convex
utility region `S`, any convex combination `∑ l, α l • u l` of operating points `u l ∈ S` with
`α ≥ 0` and `∑ l, α l = 1` already belongs to `S`, so time sharing does not enlarge `S`. -/
theorem timeSharing_mem_of_convex {N L : ℕ} {S : Set (Fin N → ℝ)} (hS : Convex ℝ S)
    {α : Fin L → ℝ} (hα_nonneg : ∀ l, 0 ≤ α l) (hα_sum : ∑ l : Fin L, α l = 1)
    {u : Fin L → Fin N → ℝ} (hu : ∀ l, u l ∈ S) :
    (∑ l : Fin L, α l • u l) ∈ S :=
  hS.sum_mem (fun l _ ↦ hα_nonneg l) hα_sum (fun l _ ↦ hu l)

/-- **Convexity Precludes Time-Sharing Gain in Weighted Max-Min Fairness (`scheduling.tex:114–116`,
`eq.maxmin`)**: when the achievable utility region `S` is convex and `uStar ∈ S` maximizes
`weightedMaxMinUtility ω` on `S`, no finite time-sharing schedule over `S` can strictly improve
`weightedMaxMinUtility ω` beyond `weightedMaxMinUtility ω uStar`. -/
theorem timeSharing_weightedMaxMinUtility_le_of_convex {N L : ℕ} [NeZero N]
    {S : Set (Fin N → ℝ)} (hS : Convex ℝ S) {ω uStar : Fin N → ℝ}
    (hMax : ∀ s ∈ S, weightedMaxMinUtility ω s ≤ weightedMaxMinUtility ω uStar)
    {α : Fin L → ℝ} (hα_nonneg : ∀ l, 0 ≤ α l) (hα_sum : ∑ l : Fin L, α l = 1)
    {u : Fin L → Fin N → ℝ} (hu : ∀ l, u l ∈ S) :
    weightedMaxMinUtility ω (∑ l : Fin L, α l • u l) ≤ weightedMaxMinUtility ω uStar :=
  hMax _ (timeSharing_mem_of_convex hS hα_nonneg hα_sum hu)

/-- **Nonconvexity Enables Strict Time-Sharing Gain (`fig.maxmin`, `scheduling.tex:116–128`)**: on
the nonconvex `2`-user SINR region of `hiddenConvexityNormMap`, equal `50%–50%` time sharing
between `![4 / 3, 0]` and `![0, 4 / 3]` in `closure (sinrRegion hiddenConvexityNormMap)` achieves
equal-weight max-min SINR `2 / 3`, whereas every single concurrent point
`s ∈ closure (sinrRegion hiddenConvexityNormMap)` satisfies
`weightedMaxMinUtility ![1, 1] s < 2 / 3`. -/
theorem timeSharing_strictly_improves_on_hiddenConvexity :
    let S := closure (sinrRegion hiddenConvexityNormMap)
    let s₁ : Fin 2 → ℝ := ![(4 / 3 : ℝ), 0]
    let s₂ : Fin 2 → ℝ := ![(0 : ℝ), 4 / 3]
    s₁ ∈ S ∧ s₂ ∈ S ∧
      weightedMaxMinUtility ![(1 : ℝ), 1] ((1 / 2 : ℝ) • s₁ + (1 / 2 : ℝ) • s₂) = 2 / 3 ∧
      ∀ s ∈ S, weightedMaxMinUtility ![(1 : ℝ), 1] s < 2 / 3 := by
  refine ⟨leftBoundaryPoint_mem_closure_sinrRegion_hiddenConvexity,
    rightBoundaryPoint_mem_closure_sinrRegion_hiddenConvexity, ?_, ?_⟩
  · rw [weightedMaxMinUtility_def]
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (by norm_num)
    · refine (Finset.le_inf'_iff _ _).mpr fun i _ ↦ ?_
      fin_cases i <;> norm_num
  · intro s hs
    rw [isNormCoupledPair_hiddenConvexity.closure_sinrRegion_eq_coneUnitBall,
      mem_coneUnitBall_iff] at hs
    have hpoly := (hiddenConvexityNormMap_spectralGauge_le_one_iff hs.1).mp hs.2
    by_contra hge
    push Not at hge
    have hs0 : 2 / 3 ≤ s 0 := by
      have h0 : weightedMaxMinUtility ![(1 : ℝ), 1] s ≤ 1 * s 0 :=
        Finset.inf'_le _ (Finset.mem_univ 0)
      linarith
    have hs1 : 2 / 3 ≤ s 1 := by
      have h1 : weightedMaxMinUtility ![(1 : ℝ), 1] s ≤ 1 * s 1 :=
        Finset.inf'_le _ (Finset.mem_univ 1)
      linarith
    nlinarith

end WeightedMaxMinAndTimeSharing

attribute [nolint defsWithUnderscore]
  AffineUplinkNetwork.addSelfInterference weightedSumRate hiddenConvexityMatrix
  hiddenConvexityBaseMatrix hiddenConvexityNoiseVec hiddenConvexityNorm
  hiddenConvexityInterferenceMap hiddenConvexityNormMap weightedMaxMinUtility

end Papers.arxiv_2507_23707
