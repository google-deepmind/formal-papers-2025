module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Sipione, Giacomo Como, "On the
   Stability of Dynamical Multi-Commodity Flow Networks", arXiv:2508.17804,
   https://arxiv.org/abs/2508.17804. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import Papers.arxiv_2508_17804.Stability

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.FieldTheory.Minpoly.Charpoly
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Main Free-Flow Stability Theorem and Global Asymptotic Stability Corollaries

Formalization of Theorem 1, Corollary 1 (single-commodity non-FIFO
global asymptotic stability), and Corollary 2 (global free-flow stability) from Section III of
Sipione and Como (`arXiv:2508.17804v1`).

## Main declarations

* `Papers.arxiv_2508_17804.TransportationNetwork.freeFlowRadius`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.freeFlowJacobian`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.freeFlowBlockJacobian`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.isHurwitzStable_freeFlowJacobian`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.isHurwitzStable_freeFlowBlockJacobian`.
* `Papers.arxiv_2508_17804.DynamicalFlowNetwork.locallyAsymptoticallyStable_of_freeFlowEquilibrium`
  and `Papers.arxiv_2508_17804.DynamicalFlowNetwork.theorem1_freeFlowStability`.
* `Papers.arxiv_2508_17804.DynamicalFlowNetwork.nonFifo_isL1NonexpansiveOn_stateSpace`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.corollary1_nonFifo_globalAsymptoticStability`.
* `Papers.arxiv_2508_17804.DynamicalFlowNetwork.corollary2_globalAsymptoticStability_of_freeFlow`.

## Source correspondence

Corresponds to `multicommodity-stability-revised.tex`
(`arXiv:2508.17804v1`):
* Section III, Theorem 1:
  `TransportationNetwork.freeFlowRadius`,
  `DynamicalFlowNetwork.isHurwitzStable_freeFlowJacobian`,
  `DynamicalFlowNetwork.locallyAsymptoticallyStable_of_freeFlowEquilibrium`,
  `DynamicalFlowNetwork.theorem1_freeFlowStability`.
* Section III, Corollary 1:
  `DynamicalFlowNetwork.nonFifo_isL1NonexpansiveOn_stateSpace`,
  `DynamicalFlowNetwork.corollary1_nonFifo_globalAsymptoticStability`.
* Section III, Corollary 2:
  `DynamicalFlowNetwork.corollary2_globalAsymptoticStability_of_freeFlow`.
-/

public section

open Filter Function Metric Set Topology
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2508_17804

section TheoremOne

variable {V E K : Type*} [Fintype V] [Fintype E] [Fintype K]

/-- Free-flow distance radius `δ̄ = inf_{x ∈ 𝒳 \ ℱ} ‖x - x^*‖₁` in `ℝ≥0∞` (`⊤` when `ℱ = 𝒳`). -/
noncomputable def TransportationNetwork.freeFlowRadius (M : TransportationNetwork V E K)
    (xStar : E × K → ℝ) : ℝ≥0∞ :=
  sInf ((fun x ↦ ENNReal.ofReal (l1Norm (x - xStar))) '' (M.stateSpace \ M.freeFlowRegion))
theorem TransportationNetwork.freeFlowRadius_def (M : TransportationNetwork V E K)
    (xStar : E × K → ℝ) :
    M.freeFlowRadius xStar =
      sInf ((fun x ↦ ENNReal.ofReal (l1Norm (x - xStar))) ''
        (M.stateSpace \ M.freeFlowRegion)) := by rfl

/-- Since `M.freeFlowRegion` is relatively open in `M.stateSpace`, every `xStar ∈ M.freeFlowRegion`
has strictly positive free-flow radius `0 < M.freeFlowRadius xStar`. -/
theorem TransportationNetwork.freeFlowRadius_pos (M : TransportationNetwork V E K)
    {xStar : E × K → ℝ} (hx_ff : xStar ∈ M.freeFlowRegion) :
    0 < M.freeFlowRadius xStar := by
  obtain ⟨U, hU_open, hU_eq⟩ := M.exists_isOpen_freeFlowRegion_eq_stateSpace_inter
  have hx_U : xStar ∈ U := (hU_eq ▸ hx_ff).2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open xStar hx_U
  rw [TransportationNetwork.freeFlowRadius_def]
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hε) (le_sInf ?_)
  rintro _ ⟨x, ⟨hx_ss, hx_nff⟩, rfl⟩
  rw [ENNReal.ofReal_le_ofReal_iff (l1Norm_nonneg _)]
  have hx_nU : x ∉ U := fun hxU ↦ hx_nff (hU_eq ▸ ⟨hx_ss, hxU⟩)
  have hdist : ε ≤ dist x xStar := by
    by_contra! hlt
    exact hx_nU (hball (Metric.mem_ball.mpr hlt))
  rw [dist_eq_norm] at hdist
  exact hdist.trans (norm_le_l1Norm (x - xStar))

theorem TransportationNetwork.l1BallENNReal_freeFlowRadius_subset_freeFlowRegion
    (M : TransportationNetwork V E K) {xStar : E × K → ℝ} :
    M.l1BallENNReal xStar (M.freeFlowRadius xStar) ⊆ M.freeFlowRegion := by
  intro x hx
  obtain ⟨hx_ss, hx_lt⟩ := M.mem_l1BallENNReal_iff.mp hx
  by_contra hx_nff
  have hle : M.freeFlowRadius xStar ≤ ENNReal.ofReal (l1Norm (x - xStar)) :=
    sInf_le ⟨x, ⟨hx_ss, hx_nff⟩, rfl⟩
  exact hx_lt.not_ge hle

theorem TransportationNetwork.l1Ball_subset_freeFlowRegion_of_le_freeFlowRadius
    (M : TransportationNetwork V E K) {xStar : E × K → ℝ} {δ : ℝ}
    (hδ : ENNReal.ofReal δ ≤ M.freeFlowRadius xStar) :
    M.l1Ball xStar δ ⊆ M.freeFlowRegion := by
  intro x hx
  obtain ⟨hx_ss, hx_lt⟩ := M.mem_l1Ball_iff.mp hx
  by_contra hx_nff
  have h1 : M.freeFlowRadius xStar ≤ ENNReal.ofReal (l1Norm (x - xStar)) :=
    sInf_le ⟨x, ⟨hx_ss, hx_nff⟩, rfl⟩
  have h2 : ENNReal.ofReal (l1Norm (x - xStar)) < ENNReal.ofReal δ := by
    by_cases hδ_pos : 0 < δ
    · exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hx_lt
    · have := l1Norm_nonneg (x - xStar)
      linarith
  exact (hδ.trans h1).not_gt h2

namespace DynamicalFlowNetwork

/-- Commodity-`k` free-flow Jacobian `-(I - (R^{(k)})ᵀ) * D^{(k)}` associated with diagonal
demand-derivative vector `d'`. -/
def freeFlowJacobian [DecidableEq E] (M : TransportationNetwork V E K) (k : K)
    (d' : E → ℝ) : Matrix E E ℝ :=
  -(1 - (M.routing k)ᵀ) * Matrix.diagonal d'
theorem freeFlowJacobian_def [DecidableEq E] (M : TransportationNetwork V E K) (k : K)
    (d' : E → ℝ) :
    freeFlowJacobian M k d' = -(1 - (M.routing k)ᵀ) * Matrix.diagonal d' := by rfl

/-- Block-diagonal full free-flow Jacobian `⊕_k -(I - (R^{(k)})ᵀ) * D^{(k)}` on `E × K`. -/
def freeFlowBlockJacobian [DecidableEq E] [DecidableEq K] (M : TransportationNetwork V E K)
    (d' : E × K → ℝ) : Matrix (E × K) (E × K) ℝ :=
  Matrix.blockDiagonal fun k ↦ freeFlowJacobian M k (fun i ↦ d' (i, k))
theorem freeFlowBlockJacobian_def [DecidableEq E] [DecidableEq K] (M : TransportationNetwork V E K)
    (d' : E × K → ℝ) :
    freeFlowBlockJacobian M d' =
      Matrix.blockDiagonal fun k ↦ freeFlowJacobian M k (fun i ↦ d' (i, k)) := by rfl

/-- **Hurwitz stability of each commodity block Jacobian**: if `0 < d' i` for all `i : E`, then
`-(1 - (M.routing k)ᵀ) * diagonal d'` is Hurwitz stable, proved via the transpose weighted
Gershgorin Lyapunov weight `lyapunovWeight (M.routing k)`. -/
theorem isHurwitzStable_freeFlowJacobian [DecidableEq E] (M : TransportationNetwork V E K)
    (k : K) {d' : E → ℝ} (hd' : ∀ i : E, 0 < d' i) :
    (freeFlowJacobian M k d').IsHurwitzStable := by
  let R := M.routing k
  have hR : IsRoutingMatrix M.graph R := M.isRoutingMatrix k
  have htrans : (freeFlowJacobian M k d')ᵀ = -(Matrix.diagonal d') * (1 - R) := by
    rw [freeFlowJacobian_def, Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose, Matrix.neg_mul]
  rw [← Matrix.isHurwitzStable_transpose_iff, htrans]
  let w : E → ℝ := lyapunovWeight R
  have hw_pos : ∀ i : E, 0 < w i := hR.lyapunovWeight_pos
  refine Matrix.isHurwitzStable_of_weighted_add_offDiagRowSum_neg hw_pos fun i ↦ ?_
  have hentry : ∀ j : E, (-(Matrix.diagonal d') * (1 - R)) i j =
      if i = j then -(d' i) else d' i * R i j := fun j ↦ by
    rw [Matrix.neg_mul, Matrix.neg_apply, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, hR.diag_eq_zero i, sub_zero, mul_one]
    · simp only [hij, ↓reduceIte, zero_sub, mul_neg, neg_neg]
  have hdiag : (-(Matrix.diagonal d') * (1 - R)) i i = -(d' i) := by
    simpa only [↓reduceIte] using hentry i
  have hoff : ∑ j ∈ Finset.univ.erase i, |(-(Matrix.diagonal d') * (1 - R)) i j| * w j =
      d' i * (w i - 1) := by
    calc ∑ j ∈ Finset.univ.erase i, |(-(Matrix.diagonal d') * (1 - R)) i j| * w j
        = ∑ j ∈ Finset.univ.erase i, (d' i * R i j) * w j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          rw [hentry j, ite_eq_right hij, abs_of_nonneg (mul_nonneg (hd' i).le (hR.nonneg i j))]
      _ = d' i * ∑ j ∈ Finset.univ.erase i, R i j * w j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = d' i * ∑ j : E, R i j * w j := by
          congr 1
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ R i j * w j) (Finset.mem_univ i),
            hR.diag_eq_zero i, zero_mul, zero_add]
      _ = d' i * (w i - 1) := by rw [hR.sum_mul_lyapunovWeight]
  rw [hdiag, hoff]
  have hlt : -(d' i) < 0 := neg_lt_zero.mpr (hd' i)
  linarith

/-- **Hurwitz stability of the full multi-commodity Jacobian** `freeFlowBlockJacobian M d'`:
the block-diagonal Jacobian has characteristic polynomial equal to the product of the per-commodity
characteristic polynomials, so every root has strictly negative real part. -/
theorem isHurwitzStable_freeFlowBlockJacobian [DecidableEq E] [DecidableEq K]
    (M : TransportationNetwork V E K) {d' : E × K → ℝ} (hd' : ∀ p : E × K, 0 < d' p) :
    (freeFlowBlockJacobian M d').IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff, freeFlowBlockJacobian_def, Matrix.charpoly_blockDiagonal]
  intro z hz
  rw [map_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨k, _, hk⟩ := hz
  have hk_hur := isHurwitzStable_freeFlowJacobian M k (fun i ↦ hd' (i, k))
  rw [Matrix.isHurwitzStable_iff] at hk_hur
  exact hk_hur z hk

private lemma freeFlow_vectorField_hasFDerivWithinAt
    {M : TransportationNetwork V E K} (N : DynamicalFlowNetwork M)
    {xStar : E × K → ℝ} {d' : E × K → ℝ}
    (hd' : ∀ p : E × K, HasDerivWithinAt (M.demand p.1 p.2) (d' p) (Ici 0) (xStar p)) :
    let G : (E × K → ℝ) → (E × K → ℝ) := fun x ⟨i, k⟩ ↦
      N.inflow (i, k) + ∑ j, M.routing k j i * M.demand j k (x (j, k)) -
        M.demand i k (x (i, k))
    HasFDerivWithinAt G
      (LinearMap.toContinuousLinearMap
        (@freeFlowBlockJacobian V E K _ _ _ (Classical.decEq E) (Classical.decEq K) M d').mulVecLin)
      M.stateSpace xStar := by
  classical
  let G : (E × K → ℝ) → (E × K → ℝ) := fun x ⟨i, k⟩ ↦
    N.inflow (i, k) + ∑ j, M.routing k j i * M.demand j k (x (j, k)) -
      M.demand i k (x (i, k))
  let A : (E × K → ℝ) →L[ℝ] (E × K → ℝ) :=
    LinearMap.toContinuousLinearMap (freeFlowBlockJacobian M d').mulVecLin
  have hJ_eq (i : E) (k : K) (h : E × K → ℝ) :
      ((freeFlowBlockJacobian M d').mulVec h) (i, k) =
        (∑ j : E, M.routing k j i * (d' (j, k) * h (j, k))) - d' (i, k) * h (i, k) := by
    rw [Matrix.mulVec, dotProduct, freeFlowBlockJacobian_def, Fintype.sum_prod_type_right]
    have hblk (k' : K) (j : E) :
        Matrix.blockDiagonal (fun k₀ ↦ freeFlowJacobian M k₀ (fun i₀ ↦ d' (i₀, k₀)))
          (i, k) (j, k') =
          if k = k' then
            (if i = j then -(d' (j, k)) else M.routing k j i * d' (j, k))
          else 0 := by
      by_cases hkk : k = k'
      · subst hkk
        simp only [↓reduceIte, Matrix.blockDiagonal_apply_eq,
          freeFlowJacobian_def, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_diagonal,
          Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
        by_cases hij : i = j
        · subst hij
          simp [(M.isRoutingMatrix k).diag_eq_zero i]
        · simp [hij, mul_comm]
      · rw [ite_eq_right hkk, Matrix.blockDiagonal_apply_ne _ _ _ hkk]
    calc ∑ k' : K, ∑ j : E,
          Matrix.blockDiagonal (fun k₀ ↦ freeFlowJacobian M k₀ (fun i₀ ↦ d' (i₀, k₀)))
            (i, k) (j, k') * h (j, k')
        = ∑ k' : K, if k = k' then
            ∑ j : E, (if i = j then -(d' (j, k)) else M.routing k j i * d' (j, k)) * h (j, k')
          else 0 := by
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          split_ifs with hkk
          · subst hkk
            refine Finset.sum_congr rfl fun j _ ↦ by
              rw [hblk k j]
              simp only [↓reduceIte]
          · exact Finset.sum_eq_zero fun j _ ↦ by
              rw [hblk k' j, ite_eq_right hkk, zero_mul]
      _ = ∑ j : E, (if i = j then -(d' (j, k)) else M.routing k j i * d' (j, k)) * h (j, k) := by
          simp
      _ = ∑ j : E, (M.routing k j i * (d' (j, k) * h (j, k)) -
            if i = j then d' (j, k) * h (j, k) else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hij
          · subst hij; simp [(M.isRoutingMatrix k).diag_eq_zero i]
          · ring
      _ = (∑ j : E, M.routing k j i * (d' (j, k) * h (j, k))) - d' (i, k) * h (i, k) := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
          simp [Finset.mem_univ]
  rw [hasFDerivWithinAt_pi']
  intro ⟨i, k⟩
  have hcoord (p : E × K) : HasFDerivWithinAt (fun x : E × K → ℝ ↦ M.demand p.1 p.2 (x p))
      ((d' p) • (ContinuousLinearMap.proj p : (E × K → ℝ) →L[ℝ] ℝ))
      M.stateSpace xStar :=
    (hd' p).comp_hasFDerivWithinAt (t := Ici 0) xStar
      (ContinuousLinearMap.proj p : (E × K → ℝ) →L[ℝ] ℝ).hasFDerivWithinAt
      (fun _ hx ↦ hx p)
  have hsum : HasFDerivWithinAt
      (fun x : E × K → ℝ ↦ ∑ j : E, M.routing k j i * M.demand j k (x (j, k)))
      (∑ j : E, M.routing k j i •
        ((d' (j, k)) • (ContinuousLinearMap.proj (j, k) : (E × K → ℝ) →L[ℝ] ℝ)))
      M.stateSpace xStar := by
    have hterm (j : E) : HasFDerivWithinAt
        (fun x : E × K → ℝ ↦ M.routing k j i * M.demand j k (x (j, k)))
        (M.routing k j i •
          ((d' (j, k)) • (ContinuousLinearMap.proj (j, k) : (E × K → ℝ) →L[ℝ] ℝ)))
        M.stateSpace xStar :=
      (hcoord (j, k)).const_smul (M.routing k j i)
    have hsum_fn :
        (fun x : E × K → ℝ ↦ ∑ j : E, M.routing k j i * M.demand j k (x (j, k))) =
          ∑ j : E, fun x : E × K → ℝ ↦ M.routing k j i * M.demand j k (x (j, k)) := by
      ext x; simp
    rw [hsum_fn]
    exact HasFDerivWithinAt.sum fun j _ ↦ hterm j
  have hfull := ((hasFDerivWithinAt_const (N.inflow (i, k)) xStar M.stateSpace).add hsum).sub
    (hcoord (i, k))
  convert hfull using 1
  ext h
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, hJ_eq i k h]
  simp

/-- **Local asymptotic stability of any free-flow equilibrium**: for every MDFN `N` and every
free-flow equilibrium `xStar ∈ M.freeFlowRegion`, `xStar` is locally asymptotically stable on
`M.stateSpace`. -/
theorem locallyAsymptoticallyStable_of_freeFlowEquilibrium [DecidableEq V]
    {M : TransportationNetwork V E K} (N : DynamicalFlowNetwork M)
    {xStar : E × K → ℝ} (hx_ff : xStar ∈ M.freeFlowRegion) (hx_eq : N.IsEquilibrium xStar) :
    N.IsAsymptoticallyStable xStar := by
  classical
  have _ : Nonempty E := M.nonempty_cells
  have _ : Nonempty K := M.nonempty_commodities
  choose d' hd'_pos hd'_deriv using fun p : E × K ↦
    (isDemandFunction_iff.mp (M.isDemandFunction p.1 p.2)).2
      (xStar p) ((M.mem_freeFlowRegion_iff.mp hx_ff).1 p)
  let A : (E × K → ℝ) →L[ℝ] (E × K → ℝ) :=
    LinearMap.toContinuousLinearMap (freeFlowBlockJacobian M d').mulVecLin
  have hA : A.IsHurwitzStable :=
    (Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff _).mpr
      (isHurwitzStable_freeFlowBlockJacobian M hd'_pos)
  let H := EuclideanSpace ℝ (E × K)
  let e : (E × K → ℝ) ≃L[ℝ] H := (EuclideanSpace.equiv (E × K) ℝ).symm
  let B : H →L[ℝ] H := (e : (E × K → ℝ) →L[ℝ] H).comp (A.comp (e.symm : H →L[ℝ] (E × K → ℝ)))
  have hB : B.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff e A).mpr hA
  let C₁ : ℝ := ‖(e : (E × K → ℝ) →L[ℝ] H)‖
  let C₂ : ℝ := ‖(e.symm : H →L[ℝ] (E × K → ℝ))‖
  have hC₁ : 0 < C₁ := norm_pos_iff.mpr fun h ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : E × K → ℝ)
    have hev : e v = 0 := by simpa using DFunLike.congr_fun h v
    exact hv (e.injective (hev.trans (map_zero e).symm))
  have hC₂ : 0 < C₂ := norm_pos_iff.mpr fun h ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : E × K → ℝ)
    exact hv (by simpa using DFunLike.congr_fun h (e v))
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by positivity
  have hlow : ∀ u : H, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := hB.le_lyapunovQuadratic
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u : H, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦ by
    calc B.lyapunovQuadratic u ≤ |B.lyapunovBilinForm u u| := le_abs_self _
      _ ≤ c₂ * ‖u‖ * ‖u‖ := hub u u
      _ = c₂ * ‖u‖ ^ 2 := by ring
  obtain ⟨U, hU_open, hU_eq⟩ := M.exists_isOpen_freeFlowRegion_eq_stateSpace_inter
  obtain ⟨r₁, hr₁, hball_U⟩ := Metric.isOpen_iff.mp hU_open xStar (hU_eq ▸ hx_ff).2
  let G : (E × K → ℝ) → (E × K → ℝ) := fun x ⟨i, k⟩ ↦
    N.inflow (i, k) + ∑ j, M.routing k j i * M.demand j k (x (j, k)) -
      M.demand i k (x (i, k))
  have hG_match : ∀ x ∈ M.freeFlowRegion, N.vectorField x = G x := fun x hx ↦ by
    ext ⟨i, k⟩; exact N.vectorField_eq_of_mem_freeFlowRegion hx i k
  have hG_zero : G xStar = 0 := by
    rw [← hG_match xStar hx_ff]
    exact (N.isEquilibrium_iff_vectorField_eq_zero.mp hx_eq).2
  have hG_deriv : HasFDerivWithinAt G A M.stateSpace xStar :=
    freeFlow_vectorField_hasFDerivWithinAt N hd'_deriv
  let η : ℝ := 1 / (4 * c₂ * C₁ * C₂)
  have hη : 0 < η := by positivity
  obtain ⟨r₂, hr₂, hrem⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp
      (Asymptotics.isLittleO_iff.mp (hasFDerivWithinAt_iff_isLittleO.mp hG_deriv) hη))
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let ρ : ℝ := r / C₂
  have hρ : 0 < ρ := div_pos hr hC₂
  let Bbar : ℝ := c₁ * (ρ / 2) ^ 2
  have hBbar : 0 < Bbar := by positivity
  let μ : ℝ := 1 / (2 * c₂)
  have hμ : 0 < μ := by positivity
  have hbelow_norm : ∀ u : H, B.lyapunovQuadratic u ≤ Bbar → ‖u‖ ≤ ρ / 2 := fun u hu ↦
    le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hu) hc₁) (by positivity)
  have hdecay_core : ∀ z ∈ M.stateSpace, B.lyapunovQuadratic (e (z - xStar)) ≤ Bbar →
      ∀ t ≥ (0 : ℝ),
        B.lyapunovQuadratic (e (N.semiflow t z - xStar)) ≤ Bbar ∧
        B.lyapunovQuadratic (e (N.semiflow t z - xStar)) ≤
          B.lyapunovQuadratic (e (z - xStar)) * Real.exp (-μ * t) := by
    intro z hz hVz0 t ht
    let x : ℝ → (E × K → ℝ) := fun s ↦ N.semiflow s z
    let y : ℝ → H := fun s ↦ e (x s - xStar)
    let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (y s)
    let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (y s) (e (N.vectorField (x s)))
    have hy_cont : ContinuousOn y (Ici 0) :=
      e.continuous.comp_continuousOn ((N.continuousOn_semiflow_time hz).sub continuousOn_const)
    have hV_cont : ContinuousOn V (Ici 0) :=
      hB.continuous_lyapunovQuadratic.comp_continuousOn hy_cont
    have hV_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici s) s := by
      intro s hs
      have hxs_d : HasDerivWithinAt x (N.vectorField (x s)) (Ici s) s :=
        (N.hasDerivWithinAt_semiflow hz hs).mono (Ici_subset_Ici.mpr hs)
      have hys_d : HasDerivWithinAt y (e (N.vectorField (x s))) (Ici s) s := by
        simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, y] using
          (e : (E × K → ℝ) →L[ℝ] H).hasFDerivAt.comp_hasDerivWithinAt s (hxs_d.sub_const xStar)
      exact hB.hasDerivWithinAt_lyapunovQuadratic_comp hys_d
    have hV_dec : ∀ s ∈ Ici (0 : ℝ), V s ≤ Bbar → V' s ≤ -μ * V s := by
      intro s hs hVs
      have hys_lt : ‖y s‖ < ρ :=
        (hbelow_norm (y s) hVs).trans_lt (half_lt_self hρ)
      have hxs_norm_lt : ‖x s - xStar‖ < r := by
        have hback : ‖x s - xStar‖ ≤ C₂ * ‖y s‖ := by
          rw [show x s - xStar = (e.symm : H →L[ℝ] (E × K → ℝ)) (y s) by simp [y]]
          exact ContinuousLinearMap.le_opNorm _ _
        calc ‖x s - xStar‖ ≤ C₂ * ‖y s‖ := hback
          _ < C₂ * ρ := mul_lt_mul_of_pos_left hys_lt hC₂
          _ = r := mul_div_cancel₀ r hC₂.ne'
      have hxs_ss : x s ∈ M.stateSpace := N.semiflow_mem_stateSpace hz hs
      have hxs_ff : x s ∈ M.freeFlowRegion := by
        rw [hU_eq]
        refine ⟨hxs_ss, hball_U ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        exact hxs_norm_lt.trans_le (min_le_left _ _)
      have hrem_s : ‖G (x s) - A (x s - xStar)‖ ≤ η * ‖x s - xStar‖ := by
        have hdist : dist (x s) xStar < r₂ := by
          rw [dist_eq_norm]; exact hxs_norm_lt.trans_le (min_le_right _ _)
        simpa only [hG_zero, sub_zero] using hrem hdist hxs_ss
      have hrem_y : ‖e (N.vectorField (x s)) - B (y s)‖ ≤ (1 / (4 * c₂)) * ‖y s‖ := by
        have h1 : e (N.vectorField (x s)) - B (y s) =
            (e : (E × K → ℝ) →L[ℝ] H) (G (x s) - A (x s - xStar)) := by
          rw [hG_match (x s) hxs_ff]
          simp [B, y, map_sub]
        have hback : ‖x s - xStar‖ ≤ C₂ * ‖y s‖ := by
          rw [show x s - xStar = (e.symm : H →L[ℝ] (E × K → ℝ)) (y s) by simp [y]]
          exact ContinuousLinearMap.le_opNorm _ _
        calc ‖e (N.vectorField (x s)) - B (y s)‖
            ≤ C₁ * ‖G (x s) - A (x s - xStar)‖ := by
              rw [h1]; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ C₁ * (η * ‖x s - xStar‖) := mul_le_mul_of_nonneg_left hrem_s hC₁.le
          _ ≤ C₁ * (η * (C₂ * ‖y s‖)) := by gcongr
          _ = (C₁ * C₂ * η) * ‖y s‖ := by ring
          _ = (1 / (4 * c₂)) * ‖y s‖ := by
              dsimp [η]; field_simp [hc₂.ne', hC₁.ne', hC₂.ne']
      set w : H := e (N.vectorField (x s)) - B (y s)
      have hV's : V' s = -(‖y s‖ ^ 2) + 2 * B.lyapunovBilinForm (y s) w := by
        dsimp only [V']
        rw [show e (N.vectorField (x s)) = B (y s) + w by simp [w],
          hB.lyapunovBilinForm_add_right, mul_add, hB.two_mul_lyapunovBilinForm_apply]
      have hpert : 2 * B.lyapunovBilinForm (y s) w ≤ (1 / 2 : ℝ) * ‖y s‖ ^ 2 := by
        have h1 : B.lyapunovBilinForm (y s) w ≤ c₂ * ‖y s‖ * ‖w‖ :=
          (le_abs_self _).trans (hub (y s) w)
        have h2 : c₂ * ‖y s‖ * ‖w‖ ≤ c₂ * ‖y s‖ * ((1 / (4 * c₂)) * ‖y s‖) :=
          mul_le_mul_of_nonneg_left hrem_y (by positivity)
        have h3 : c₂ * ‖y s‖ * ((1 / (4 * c₂)) * ‖y s‖) = (1 / 4 : ℝ) * ‖y s‖ ^ 2 := by
          field_simp [hc₂.ne']
        linarith
      have hdiv : V s / c₂ ≤ ‖y s‖ ^ 2 := (div_le_iff₀ hc₂).mpr (by rw [mul_comm]; exact hup (y s))
      calc V' s ≤ -(1 / 2 : ℝ) * ‖y s‖ ^ 2 := by linarith
        _ ≤ -(1 / 2 : ℝ) * (V s / c₂) := mul_le_mul_of_nonpos_left hdiv (by norm_num)
        _ = -μ * V s := by dsimp [μ]; ring
    have hV0 : V 0 ≤ Bbar := by simpa [V, y, x] using hVz0
    have hbar :=
      ODE.le_of_hasDerivWithinAt_le_neg_below_barrier hμ hBbar hV_cont hV_deriv hV0 hV_dec ht
    simpa [V, y, x] using hbar
  let cardEK : ℝ := max 1 (Fintype.card (E × K) : ℝ)
  have hcard_pos : 0 < cardEK := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hl1_from_V : ∀ z : E × K → ℝ, ∀ Mval : ℝ, 0 ≤ Mval →
      B.lyapunovQuadratic (e (z - xStar)) ≤ c₁ * (Mval / (cardEK * C₂)) ^ 2 →
      l1Norm (z - xStar) ≤ Mval := by
    intro z Mval hMval hVz
    have hy_sq : ‖e (z - xStar)‖ ^ 2 ≤ (Mval / (cardEK * C₂)) ^ 2 :=
      le_of_mul_le_mul_left ((hlow _).trans hVz) hc₁
    have hy_le : ‖e (z - xStar)‖ ≤ Mval / (cardEK * C₂) :=
      le_of_sq_le_sq hy_sq (by positivity)
    have hz_norm : ‖z - xStar‖ ≤ C₂ * ‖e (z - xStar)‖ := by
      rw [show z - xStar = (e.symm : H →L[ℝ] (E × K → ℝ)) (e (z - xStar)) by simp]
      exact ContinuousLinearMap.le_opNorm _ _
    calc l1Norm (z - xStar)
        ≤ (Fintype.card (E × K) : ℝ) * ‖z - xStar‖ := l1Norm_le_card_mul_norm _
      _ ≤ cardEK * ‖z - xStar‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ ≤ cardEK * (C₂ * ‖e (z - xStar)‖) := mul_le_mul_of_nonneg_left hz_norm hcard_pos.le
      _ ≤ cardEK * (C₂ * (Mval / (cardEK * C₂))) := by gcongr
      _ = Mval := by field_simp [hcard_pos.ne', hC₂.ne']
  have hV_from_l1 : ∀ z : E × K → ℝ, ∀ Mval : ℝ, 0 ≤ Mval →
      l1Norm (z - xStar) ≤ Mval →
      B.lyapunovQuadratic (e (z - xStar)) ≤ c₂ * (C₁ * Mval) ^ 2 := by
    intro z Mval hMval hzl1
    have hy_le : ‖e (z - xStar)‖ ≤ C₁ * Mval :=
      (ContinuousLinearMap.le_opNorm (e : (E × K → ℝ) →L[ℝ] H) (z - xStar)).trans
        (mul_le_mul_of_nonneg_left ((norm_le_l1Norm _).trans hzl1) hC₁.le)
    calc B.lyapunovQuadratic (e (z - xStar))
        ≤ c₂ * ‖e (z - xStar)‖ ^ 2 := hup _
      _ ≤ c₂ * (C₁ * Mval) ^ 2 := by gcongr
  rw [N.isAsymptoticallyStable_def, N.isStable_def]
  refine ⟨⟨hx_eq, fun ε hε ↦ ?_⟩, ?_⟩
  · let η₀ : ℝ := min (ρ / 2) (ε / (2 * cardEK * C₂))
    have hη₀ : 0 < η₀ := lt_min (half_pos hρ) (by positivity)
    let δ : ℝ := (Real.sqrt (c₁ / c₂) * η₀) / C₁
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun z hz t ht ↦ ?_⟩
    rw [M.mem_l1Ball_iff] at hz
    have hVz0 : B.lyapunovQuadratic (e (z - xStar)) ≤ c₁ * η₀ ^ 2 := by
      calc B.lyapunovQuadratic (e (z - xStar))
          ≤ c₂ * (C₁ * δ) ^ 2 := hV_from_l1 z δ hδ.le hz.2.le
        _ = c₂ * (Real.sqrt (c₁ / c₂) * η₀) ^ 2 := by
            dsimp [δ]; rw [mul_div_cancel₀ _ hC₁.ne']
        _ = c₂ * ((c₁ / c₂) * η₀ ^ 2) := by
            rw [mul_pow, Real.sq_sqrt (div_pos hc₁ hc₂).le]
        _ = c₁ * η₀ ^ 2 := by field_simp [hc₂.ne']
    have hVz0_bar : B.lyapunovQuadratic (e (z - xStar)) ≤ Bbar :=
      hVz0.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hη₀.le (min_le_left _ _) 2) hc₁.le)
    obtain ⟨_, hVexp⟩ := hdecay_core z hz.1 hVz0_bar t ht
    have hexp_le : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hVt_le : B.lyapunovQuadratic (e (N.semiflow t z - xStar)) ≤
        c₁ * ((ε / 2) / (cardEK * C₂)) ^ 2 := by
      have hη_sq : η₀ ^ 2 ≤ ((ε / 2) / (cardEK * C₂)) ^ 2 := by
        refine pow_le_pow_left₀ hη₀.le ?_ 2
        exact (min_le_right _ _).trans_eq (by ring)
      calc B.lyapunovQuadratic (e (N.semiflow t z - xStar))
          ≤ B.lyapunovQuadratic (e (z - xStar)) * Real.exp (-μ * t) := hVexp
        _ ≤ (c₁ * η₀ ^ 2) * 1 := mul_le_mul hVz0 hexp_le (Real.exp_pos _).le (by positivity)
        _ ≤ c₁ * ((ε / 2) / (cardEK * C₂)) ^ 2 := by nlinarith
    exact M.mem_l1Ball_iff.mpr ⟨N.semiflow_mem_stateSpace hz.1 ht,
      (hl1_from_V _ (ε / 2) (half_pos hε).le hVt_le).trans_lt (half_lt_self hε)⟩
  · let δ_att : ℝ := (Real.sqrt (c₁ / c₂) * (ρ / 2)) / C₁
    have hδ_att : 0 < δ_att := by positivity
    refine ⟨δ_att, hδ_att, fun z hz ↦ N.mem_regionOfAttraction_iff.mpr ?_⟩
    rw [M.mem_l1Ball_iff] at hz
    refine ⟨hz.1, ?_⟩
    have hVz0_bar : B.lyapunovQuadratic (e (z - xStar)) ≤ Bbar := by
      calc B.lyapunovQuadratic (e (z - xStar))
          ≤ c₂ * (C₁ * δ_att) ^ 2 := hV_from_l1 z δ_att hδ_att.le hz.2.le
        _ = c₂ * (Real.sqrt (c₁ / c₂) * (ρ / 2)) ^ 2 := by
            dsimp [δ_att]; rw [mul_div_cancel₀ _ hC₁.ne']
        _ = Bbar := by
            rw [mul_pow, Real.sq_sqrt (div_pos hc₁ hc₂).le]
            dsimp [Bbar]; field_simp [hc₂.ne']
    rw [Metric.tendsto_atTop]
    intro ε hε
    let T : ℝ := max 0 (Real.log ((Bbar + 1) / (c₁ * (ε / C₂) ^ 2)) / μ)
    refine ⟨T, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_left 0 _).trans ht
    have ht_log : Real.log ((Bbar + 1) / (c₁ * (ε / C₂) ^ 2)) / μ ≤ t :=
      (le_max_right 0 _).trans ht
    obtain ⟨_, hVexp⟩ := hdecay_core z hz.1 hVz0_bar t ht0
    have hden_pos : 0 < c₁ * (ε / C₂) ^ 2 := by positivity
    have hnum_pos : 0 < Bbar + 1 := by positivity
    have hexp_le : (Bbar + 1) * Real.exp (-μ * t) ≤ c₁ * (ε / C₂) ^ 2 := by
      have h1 : Real.log ((Bbar + 1) / (c₁ * (ε / C₂) ^ 2)) ≤ μ * t := by
        linarith [(div_le_iff₀ hμ).mp ht_log]
      have h2 : (Bbar + 1) / (c₁ * (ε / C₂) ^ 2) ≤ Real.exp (μ * t) :=
        (Real.log_le_iff_le_exp (div_pos hnum_pos hden_pos)).mp h1
      have h4 : Bbar + 1 ≤ c₁ * (ε / C₂) ^ 2 * Real.exp (μ * t) := by
        have := (div_le_iff₀ hden_pos).mp h2; linarith
      have h0 : μ * t + (-μ * t) = 0 := by ring
      calc (Bbar + 1) * Real.exp (-μ * t)
          ≤ (c₁ * (ε / C₂) ^ 2 * Real.exp (μ * t)) * Real.exp (-μ * t) :=
            mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
        _ = c₁ * (ε / C₂) ^ 2 * (Real.exp (μ * t) * Real.exp (-μ * t)) := by ring
        _ = c₁ * (ε / C₂) ^ 2 := by rw [← Real.exp_add, h0, Real.exp_zero, mul_one]
    have hVt_lt : B.lyapunovQuadratic (e (N.semiflow t z - xStar)) < c₁ * (ε / C₂) ^ 2 := by
      calc B.lyapunovQuadratic (e (N.semiflow t z - xStar))
          ≤ B.lyapunovQuadratic (e (z - xStar)) * Real.exp (-μ * t) := hVexp
        _ ≤ Bbar * Real.exp (-μ * t) := mul_le_mul_of_nonneg_right hVz0_bar (Real.exp_pos _).le
        _ < (Bbar + 1) * Real.exp (-μ * t) :=
            mul_lt_mul_of_pos_right (lt_add_one Bbar) (Real.exp_pos _)
        _ ≤ c₁ * (ε / C₂) ^ 2 := hexp_le
    have hy_sq : ‖e (N.semiflow t z - xStar)‖ ^ 2 < (ε / C₂) ^ 2 :=
      lt_of_mul_lt_mul_left ((hlow _).trans_lt hVt_lt) hc₁.le
    have hy_lt : ‖e (N.semiflow t z - xStar)‖ < ε / C₂ := by
      by_contra! hge
      exact hy_sq.not_ge (pow_le_pow_left₀ (by positivity) hge 2)
    rw [dist_eq_norm]
    have hback : ‖N.semiflow t z - xStar‖ ≤ C₂ * ‖e (N.semiflow t z - xStar)‖ := by
      rw [show N.semiflow t z - xStar =
        (e.symm : H →L[ℝ] (E × K → ℝ)) (e (N.semiflow t z - xStar)) by simp]
      exact ContinuousLinearMap.le_opNorm _ _
    calc ‖N.semiflow t z - xStar‖
        ≤ C₂ * ‖e (N.semiflow t z - xStar)‖ := hback
      _ < C₂ * (ε / C₂) := mul_lt_mul_of_pos_left hy_lt hC₂
      _ = ε := mul_div_cancel₀ ε hC₂.ne'

/-- **Theorem 1**: if `N.inflow ∈ M.stabilityRegion`, then the unique
free-flow equilibrium `x^* = M.freeFlowEquilibrium N.inflow ∈ M.freeFlowRegion` is locally
asymptotically stable, `0 < M.freeFlowRadius x^* ≤ N.maxNonexpansiveRadius x^*`, and
`M.l1BallENNReal x^* (M.freeFlowRadius x^*) ⊆ M.l1BallENNReal x^* (N.maxNonexpansiveRadius x^*) ⊆
N.regionOfAttraction x^*`. -/
theorem theorem1_freeFlowStability [DecidableEq V] [DecidableEq E]
    {M : TransportationNetwork V E K} (N : DynamicalFlowNetwork M)
    (hin : N.inflow ∈ M.stabilityRegion) :
    M.freeFlowEquilibrium N.inflow ∈ M.freeFlowRegion ∧
      N.IsEquilibrium (M.freeFlowEquilibrium N.inflow) ∧
      0 < M.freeFlowRadius (M.freeFlowEquilibrium N.inflow) ∧
      N.IsAsymptoticallyStable (M.freeFlowEquilibrium N.inflow) ∧
      M.freeFlowRadius (M.freeFlowEquilibrium N.inflow) ≤
        N.maxNonexpansiveRadius (M.freeFlowEquilibrium N.inflow) ∧
      M.l1BallENNReal (M.freeFlowEquilibrium N.inflow)
          (M.freeFlowRadius (M.freeFlowEquilibrium N.inflow)) ⊆
        M.l1BallENNReal (M.freeFlowEquilibrium N.inflow)
          (N.maxNonexpansiveRadius (M.freeFlowEquilibrium N.inflow)) ∧
      M.l1BallENNReal (M.freeFlowEquilibrium N.inflow)
          (N.maxNonexpansiveRadius (M.freeFlowEquilibrium N.inflow)) ⊆
        N.regionOfAttraction (M.freeFlowEquilibrium N.inflow) := by
  obtain ⟨xStar, hx_ff, hx_eq⟩ := N.existsUnique_freeFlowEquilibrium_iff.mpr hin
  have hx_canon : xStar = M.freeFlowEquilibrium N.inflow := N.eq_freeFlowEquilibrium hx_ff hx_eq
  subst hx_canon
  have hpos : 0 < M.freeFlowRadius (M.freeFlowEquilibrium N.inflow) :=
    M.freeFlowRadius_pos hx_ff
  have has : N.IsAsymptoticallyStable (M.freeFlowEquilibrium N.inflow) :=
    N.locallyAsymptoticallyStable_of_freeFlowEquilibrium hx_ff hx_eq
  have hrad_le : M.freeFlowRadius (M.freeFlowEquilibrium N.inflow) ≤
      N.maxNonexpansiveRadius (M.freeFlowEquilibrium N.inflow) := by
    rw [maxNonexpansiveRadius_def]
    refine le_of_forall_lt fun r hr ↦ ?_
    obtain ⟨q, hrq, hq_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
    have hq_pos : 0 < (q : ℝ) := by
      have : (0 : ℝ≥0∞) < (q : ℝ≥0) := pos_of_gt hrq
      exact NNReal.coe_pos.mpr (ENNReal.coe_pos.mp this)
    have hsub_ff : M.l1Ball (M.freeFlowEquilibrium N.inflow) (q : ℝ) ⊆ M.freeFlowRegion :=
      M.l1Ball_subset_freeFlowRegion_of_le_freeFlowRadius (ENNReal.ofReal_coe_nnreal ▸ hq_lt.le)
    have hnonexp : N.IsL1NonexpansiveOn (M.l1Ball (M.freeFlowEquilibrium N.inflow) (q : ℝ)) :=
      N.isL1NonexpansiveOn_of_subset_freeFlowRegion hsub_ff
    exact hrq.trans_le (le_sSup ⟨(q : ℝ), hq_pos, ENNReal.ofReal_coe_nnreal.symm, hnonexp⟩)
  have hball_sub : M.l1BallENNReal (M.freeFlowEquilibrium N.inflow)
        (M.freeFlowRadius (M.freeFlowEquilibrium N.inflow)) ⊆
      M.l1BallENNReal (M.freeFlowEquilibrium N.inflow)
        (N.maxNonexpansiveRadius (M.freeFlowEquilibrium N.inflow)) :=
    fun _ hx ↦ M.mem_l1BallENNReal_iff.mpr
      ⟨(M.mem_l1BallENNReal_iff.mp hx).1, (M.mem_l1BallENNReal_iff.mp hx).2.trans_le hrad_le⟩
  exact ⟨hx_ff, hx_eq, hpos, has, hrad_le, hball_sub,
    N.l1Ball_maxNonexpansiveRadius_subset_attr has⟩

end DynamicalFlowNetwork

end TheoremOne

section Corollaries

variable {V E K : Type*} [Fintype V] [Fintype E] [Fintype K]

namespace DynamicalFlowNetwork

/-! ### 1. Corollary 1: Single-commodity non-FIFO global asymptotic stability -/

private lemma nonFifoScale_antitone_of_le [Unique K]
    {M : TransportationNetwork V E K} {x y : E × K → ℝ}
    (hx : x ∈ M.stateSpace) (hy : y ∈ M.stateSpace) (hxy : x ≤ y) (l : E) :
    M.nonFifoScale y l ≤ M.nonFifoScale x l := by
  classical
  by_cases hl : l ∈ M.graph.onRamps
  · rw [TransportationNetwork.nonFifoScale_def, TransportationNetwork.nonFifoScale_def,
      M.desiredInflow_eq_zero_of_mem_onRamps y hl, M.desiredInflow_eq_zero_of_mem_onRamps x hl]
    simp
  · have hD_le : M.desiredInflow x l ≤ M.desiredInflow y l := by
      rw [TransportationNetwork.desiredInflow_def, TransportationNetwork.desiredInflow_def,
        Fintype.sum_unique (ι := K), Fintype.sum_unique (ι := K)]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
        ((M.isRoutingMatrix default).nonneg j l)
      exact (M.isDemandFunction j default).monotoneOn (hx (j, default)) (hy (j, default))
        (hxy (j, default))
    have hS_le : M.supply l (∑ h : K, y (l, h)) ≤ M.supply l (∑ h : K, x (l, h)) := by
      simp only [Fintype.sum_unique (ι := K)]
      exact (M.isSupplyFunction l hl).antitoneOn (hx (l, default)) (hy (l, default))
        (hxy (l, default))
    have hSx_nn : 0 ≤ M.supply l (∑ h : K, x (l, h)) :=
      (M.isSupplyFunction l hl).nonneg (Finset.sum_nonneg fun h _ ↦ hx (l, h))
    have hSy_nn : 0 ≤ M.supply l (∑ h : K, y (l, h)) :=
      (M.isSupplyFunction l hl).nonneg (Finset.sum_nonneg fun h _ ↦ hy (l, h))
    rw [TransportationNetwork.nonFifoScale_def, TransportationNetwork.nonFifoScale_def]
    split_ifs with hy0 hx0 hx0
    · exact le_rfl
    · exact absurd (hD_le.trans hy0) hx0
    · exact min_le_left 1 _
    · have hDx_pos : 0 < M.desiredInflow x l := lt_of_not_ge hx0
      have hDy_pos : 0 < M.desiredInflow y l := lt_of_not_ge hy0
      refine min_le_min_left 1 ?_
      calc M.supply l (∑ h : K, y (l, h)) / M.desiredInflow y l
          ≤ M.supply l (∑ h : K, x (l, h)) / M.desiredInflow y l :=
            div_le_div_of_nonneg_right hS_le hDy_pos.le
        _ ≤ M.supply l (∑ h : K, x (l, h)) / M.desiredInflow x l :=
            div_le_div_of_nonneg_left hSx_nn hDx_pos hD_le

private lemma nonFifo_vectorField_cooperative [Unique K] [DecidableEq V]
    {M : TransportationNetwork V E K} {lam : E × K → ℝ} (hlam : M.IsExogenousInflow lam)
    (hdem_lip : ∀ i k, IsLocallyLipschitzOnIci (M.demand i k))
    {x y : E × K → ℝ} (hx : x ∈ M.stateSpace) (hy : y ∈ M.stateSpace) (hxy : x ≤ y)
    {i : E} (hi_eq : x (i, default) = y (i, default)) :
    (M.nonFifoNetwork hlam hdem_lip).vectorField x (i, default) ≤
      (M.nonFifoNetwork hlam hdem_lip).vectorField y (i, default) := by
  let N := M.nonFifoNetwork hlam hdem_lip
  have hin_le : ∑ j : E, M.nonFifoFlow x j i default ≤ ∑ j : E, M.nonFifoFlow y j i default := by
    by_cases hi : i ∈ M.graph.onRamps
    · have h0 : ∀ z : E × K → ℝ, ∑ j : E, M.nonFifoFlow z j i default = 0 := fun z ↦ by
        simp only [TransportationNetwork.nonFifoFlow_def, ← Finset.sum_mul]
        have hd0 : M.desiredInflow z i = 0 := M.desiredInflow_eq_zero_of_mem_onRamps z hi
        rw [TransportationNetwork.desiredInflow_def, Fintype.sum_unique (ι := K)] at hd0
        rw [hd0, zero_mul]
      rw [h0 x, h0 y]
    · have hsum_eq : ∀ z ∈ M.stateSpace, ∑ j : E, M.nonFifoFlow z j i default =
          min (M.desiredInflow z i) (M.supply i (z (i, default))) := by
        intro z hz
        simp only [TransportationNetwork.nonFifoFlow_def, ← Finset.sum_mul]
        have hD_eq : ∑ j : E, M.routing default j i * M.demand j default (z (j, default)) =
            M.desiredInflow z i := by
          rw [TransportationNetwork.desiredInflow_def, Fintype.sum_unique (ι := K)]
        rw [hD_eq, TransportationNetwork.nonFifoScale_def]
        split_ifs with h0
        · have h0' : M.desiredInflow z i = 0 := le_antisymm h0 (M.desiredInflow_nonneg hz i)
          rw [h0', zero_mul, min_eq_left ((M.isSupplyFunction i hi).nonneg (hz (i, default)))]
        · have hD_pos : 0 < M.desiredInflow z i := lt_of_not_ge h0
          simp only [Fintype.sum_unique (ι := K)]
          rcases le_total (M.desiredInflow z i) (M.supply i (z (i, default))) with hle | hge
          · rw [min_eq_left ((one_le_div hD_pos).mpr hle), mul_one, min_eq_left hle]
          · rw [min_eq_right ((div_le_one hD_pos).mpr hge), mul_div_cancel₀ _ hD_pos.ne',
              min_eq_right hge]
      rw [hsum_eq x hx, hsum_eq y hy, hi_eq]
      refine min_le_min_right _ ?_
      rw [TransportationNetwork.desiredInflow_def, TransportationNetwork.desiredInflow_def,
        Fintype.sum_unique (ι := K), Fintype.sum_unique (ι := K)]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
        ((M.isRoutingMatrix default).nonneg j i)
      exact (M.isDemandFunction j default).monotoneOn (hx (j, default)) (hy (j, default))
        (hxy (j, default))
  have hout_le : N.outflow y i default ≤ N.outflow x i default := by
    by_cases hi : i ∈ M.graph.offRamps
    · rw [N.outflow_of_mem_offRamps y hi, N.outflow_of_mem_offRamps x hi, hi_eq]
    · rw [N.outflow_of_notMem_offRamps y hi, N.outflow_of_notMem_offRamps x hi]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      simp only [N, TransportationNetwork.nonFifoNetwork_flow,
        TransportationNetwork.nonFifoFlow_def, hi_eq]
      exact mul_le_mul_of_nonneg_left (nonFifoScale_antitone_of_le hx hy hxy l)
        (mul_nonneg ((M.isRoutingMatrix default).nonneg i l)
          ((M.isDemandFunction i default).nonneg (hy (i, default))))
  change N.vectorField x (i, default) ≤ N.vectorField y (i, default)
  rw [N.vectorField_def, N.vectorField_def]
  simp only [N, TransportationNetwork.nonFifoNetwork_flow,
    TransportationNetwork.nonFifoNetwork_inflow]
  linarith

private lemma sum_vectorField_antitone_of_le [Unique K] [DecidableEq V]
    {M : TransportationNetwork V E K} (N : DynamicalFlowNetwork M)
    {x y : E × K → ℝ} (hx : x ∈ M.stateSpace) (hy : y ∈ M.stateSpace) (hxy : x ≤ y) :
    ∑ p : E × K, N.vectorField y p ≤ ∑ p : E × K, N.vectorField x p := by
  classical
  have hsum : ∀ z ∈ M.stateSpace, ∑ p : E × K, N.vectorField z p =
      (∑ i : E, N.inflow (i, default)) -
        ∑ i ∈ Finset.univ.filter (fun i : E ↦ i ∈ M.graph.offRamps),
          M.demand i default (z (i, default)) := by
    intro z hz
    rw [Fintype.sum_prod_type_right, Fintype.sum_unique (ι := K)]
    simp_rw [vectorField_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hcomm : ∑ i : E, ∑ j : E, N.flow z j i default = ∑ j : E, ∑ i : E, N.flow z j i default :=
      Finset.sum_comm
    rw [hcomm]
    have hsplit : ∑ j : E, N.outflow z j default =
        (∑ j ∈ Finset.univ.filter (fun j : E ↦ j ∈ M.graph.offRamps),
          M.demand j default (z (j, default))) +
        ∑ j ∈ Finset.univ.filter (fun j : E ↦ j ∉ M.graph.offRamps),
          ∑ i : E, N.flow z j i default := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : E ↦ j ∈ M.graph.offRamps)]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        exact N.outflow_of_mem_offRamps z (Finset.mem_filter.mp hj).2 default
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        exact N.outflow_of_notMem_offRamps z (Finset.mem_filter.mp hj).2 default
    have hflow_split : ∑ j : E, ∑ i : E, N.flow z j i default =
        ∑ j ∈ Finset.univ.filter (fun j : E ↦ j ∉ M.graph.offRamps),
          ∑ i : E, N.flow z j i default := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : E ↦ j ∈ M.graph.offRamps)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : E ↦ j ∈ M.graph.offRamps),
          ∑ i : E, N.flow z j i default = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        exact N.flow_eq_zero_of_notMem_adjacentPairs hz
          (fun hp ↦ M.graph.fst_notMem_offRamps_of_mem_adjacentPairs hp
            (Finset.mem_filter.mp hj).2) default
      rw [hzero, zero_add]
    rw [hsplit, hflow_split]
    ring
  rw [hsum y hy, hsum x hx]
  refine sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ ?_) _
  exact (M.isDemandFunction i default).monotoneOn (hx (i, default)) (hy (i, default))
    (hxy (i, default))

private lemma hasDerivAt_posPart_sq (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ 2) (2 * max 0 r) r := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · have hev : (fun x : ℝ ↦ (max 0 x) ^ 2) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hneg] with x hx
      rw [max_eq_left hx.le, sq, zero_mul]
    rw [max_eq_left hneg.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_zero, Real.norm_eq_abs]
    have hle : |max 0 h| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [max_eq_left h0, abs_zero]; exact abs_nonneg h
      · rw [max_eq_right h0]
    calc |(max 0 h) ^ 2| = |max 0 h| ^ 2 := abs_pow _ 2
      _ ≤ |h| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = |h| * |h| := sq _
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hev : (fun x : ℝ ↦ (max 0 x) ^ 2) =ᶠ[𝓝 r] fun x ↦ x ^ 2 := by
      filter_upwards [Ioi_mem_nhds hpos] with x hx
      rw [max_eq_right hx.le]
    rw [max_eq_right hpos.le]
    exact ((hasDerivAt_pow 2 r).congr_deriv (by ring)).congr_of_eventuallyEq hev

private lemma nonFifo_semiflow_mono [Unique K] [DecidableEq V]
    {M : TransportationNetwork V E K} {lam : E × K → ℝ} (hlam : M.IsExogenousInflow lam)
    (hdem_lip : ∀ i k, IsLocallyLipschitzOnIci (M.demand i k))
    {x₀ y₀ : E × K → ℝ} (hx₀ : x₀ ∈ M.stateSpace) (hy₀ : y₀ ∈ M.stateSpace) (hxy₀ : x₀ ≤ y₀)
    {t : ℝ} (ht : 0 ≤ t) :
    (M.nonFifoNetwork hlam hdem_lip).semiflow t x₀ ≤
      (M.nonFifoNetwork hlam hdem_lip).semiflow t y₀ := by
  let N := M.nonFifoNetwork hlam hdem_lip
  let lamTot : ℝ := ∑ p, N.inflow p
  have hlam_nn : 0 ≤ lamTot := Finset.sum_nonneg fun p _ ↦ N.isExogenousInflow.nonneg p
  let R : ℝ := l1Norm x₀ + l1Norm y₀ + lamTot * t + 1
  have hR_nn : 0 ≤ R := by have := l1Norm_nonneg x₀; have := l1Norm_nonneg y₀; positivity
  obtain ⟨L, hL⟩ := N.exists_lipschitzOnWith_vectorField hR_nn
  have hbox : ∀ z ∈ M.stateSpace, l1Norm z ≤ l1Norm x₀ + l1Norm y₀ →
      ∀ s ∈ Icc 0 t, N.semiflow s z ∈ {w ∈ M.stateSpace | ∀ p, w p ≤ R} := by
    intro z hz hzl1 s hs
    refine ⟨N.semiflow_mem_stateSpace hz hs.1, fun p ↦ ?_⟩
    let S : ℝ → ℝ := fun r ↦ ∑ q, N.semiflow r z q
    have hS_cont : ContinuousOn S (Icc 0 s) := by
      have hq (q : E × K) : ContinuousOn (fun r ↦ N.semiflow r z q) (Icc 0 s) :=
        (continuous_apply q).comp_continuousOn
          ((N.continuousOn_semiflow_time hz).mono Icc_subset_Ici_self)
      change ContinuousOn (fun r ↦ ∑ q, N.semiflow r z q) (Icc 0 s); fun_prop
    have hS_deriv : ∀ r ∈ interior (Icc 0 s),
        HasDerivWithinAt (fun r ↦ S r - lamTot * r)
          ((∑ q, N.vectorField (N.semiflow r z) q) - lamTot) (interior (Icc 0 s)) r := by
      intro r hr; rw [interior_Icc] at hr
      have hdS : HasDerivAt S (∑ q, N.vectorField (N.semiflow r z) q) r :=
        HasDerivAt.fun_sum fun q _ ↦ (hasDerivAt_pi.mp (N.hasDerivAt_semiflow hz hr.1)) q
      have hlin : HasDerivAt (fun u : ℝ ↦ lamTot * u) lamTot r := by
        have hd := (hasDerivAt_id r).const_mul lamTot; rwa [mul_one] at hd
      exact (hdS.sub hlin).hasDerivWithinAt
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos
      (f := fun r ↦ S r - lamTot * r)
      (f' := fun r ↦ (∑ q, N.vectorField (N.semiflow r z) q) - lamTot)
      (convex_Icc 0 s) (hS_cont.sub (continuous_const.mul continuous_id).continuousOn) hS_deriv
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        refine sub_nonpos.mpr ?_
        dsimp only [lamTot]
        rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
        exact Finset.sum_le_sum fun k _ ↦
          N.sum_vectorField_le_sum_inflow (N.semiflow_mem_stateSpace hz hr.1.le) k)
    have h1 := hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    have hS0 : S 0 = l1Norm z := by
      simp only [S, semiflow_zero, l1Norm_def]
      exact Finset.sum_congr rfl fun q _ ↦ (abs_of_nonneg (hz q)).symm
    dsimp only at h1; rw [hS0, mul_zero, sub_zero] at h1
    have hlam_s : lamTot * s ≤ lamTot * t := mul_le_mul_of_nonneg_left hs.2 hlam_nn
    exact (Finset.single_le_sum (fun q _ ↦ N.semiflow_mem_stateSpace hz hs.1 q)
      (Finset.mem_univ p)).trans (by dsimp [R]; linarith)
  let u : ℝ → E × K → ℝ := fun s ↦ N.semiflow s x₀
  let v : ℝ → E × K → ℝ := fun s ↦ N.semiflow s y₀
  let Efn : ℝ → ℝ := fun s ↦ ∑ p : E × K, (max 0 (u s p - v s p)) ^ 2
  let Efn' : ℝ → ℝ := fun s ↦
    ∑ p : E × K, 2 * max 0 (u s p - v s p) * (N.vectorField (u s) p - N.vectorField (v s) p)
  have hE_cont : ContinuousOn Efn (Icc 0 t) := by
    have hq (p : E × K) : ContinuousOn (fun s ↦ (max 0 (u s p - v s p)) ^ 2) (Icc 0 t) := by
      have hp : ContinuousOn (fun s ↦ u s p - v s p) (Icc 0 t) :=
        ((continuous_apply p).comp_continuousOn
          ((N.continuousOn_semiflow_time hx₀).mono Icc_subset_Ici_self)).sub
          ((continuous_apply p).comp_continuousOn
            ((N.continuousOn_semiflow_time hy₀).mono Icc_subset_Ici_self))
      exact ((continuous_const.max continuous_id).pow 2).comp_continuousOn hp
    change ContinuousOn (fun s ↦ ∑ p : E × K, (max 0 (u s p - v s p)) ^ 2) (Icc 0 t); fun_prop
  have hE_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt Efn (Efn' s) (Ici s) s := by
    intro s hs
    have hsum :
        HasDerivWithinAt (fun r ↦ ∑ p : E × K, (max 0 (u r p - v r p)) ^ 2) (Efn' s) (Ici s) s :=
      HasDerivWithinAt.fun_sum fun p _ ↦ ?_
    · exact hsum
    · have hu_d : HasDerivWithinAt (fun r ↦ u r p) (N.vectorField (u s) p) (Ici s) s :=
        (hasDerivWithinAt_pi.mp ((N.hasDerivWithinAt_semiflow hx₀ hs.1).mono
          (Ici_subset_Ici.mpr hs.1))) p
      have hv_d : HasDerivWithinAt (fun r ↦ v r p) (N.vectorField (v s) p) (Ici s) s :=
        (hasDerivWithinAt_pi.mp ((N.hasDerivWithinAt_semiflow hy₀ hs.1).mono
          (Ici_subset_Ici.mpr hs.1))) p
      exact (hasDerivAt_posPart_sq (u s p - v s p)).comp_hasDerivWithinAt s (hu_d.sub hv_d)
  let C : ℝ := 2 * (L : ℝ) * (Fintype.card (E × K) : ℝ)
  have hE_le : ∀ s ∈ Ico 0 t, Efn' s ≤ -(-C) * Efn s := by
    intro s hs
    have hs_cc : s ∈ Icc 0 t := Ico_subset_Icc_self hs
    have hxu := hbox x₀ hx₀ (le_add_of_nonneg_right (l1Norm_nonneg y₀)) s hs_cc
    have hyv := hbox y₀ hy₀ (le_add_of_nonneg_left (l1Norm_nonneg x₀)) s hs_cc
    let m : E × K → ℝ := fun p ↦ max (u s p) (v s p)
    have hm_box : m ∈ {w ∈ M.stateSpace | ∀ p, w p ≤ R} := by
      refine ⟨fun p ↦ le_max_of_le_left (hxu.1 p), fun p ↦ max_le (hxu.2 p) (hyv.2 p)⟩
    let w : E × K → ℝ := fun p ↦ max 0 (u s p - v s p)
    have hw_nn : ∀ p, 0 ≤ w p := fun _ ↦ le_max_left 0 _
    have hm_sub_v : ∀ p, m p - v s p = w p := fun p ↦ by
      dsimp only [m, w]
      rcases le_total (u s p) (v s p) with hle | hge
      · rw [max_eq_right hle, sub_self, max_eq_left (sub_nonpos.mpr hle)]
      · rw [max_eq_left hge, max_eq_right (sub_nonneg.mpr hge)]
    have hdist_mv : dist m (v s) ≤ ∑ q : E × K, w q := by
      rw [dist_pi_le_iff (Finset.sum_nonneg fun q _ ↦ hw_nn q)]
      intro p
      rw [Real.dist_eq, hm_sub_v p, abs_of_nonneg (hw_nn p)]
      exact Finset.single_le_sum (fun q _ ↦ hw_nn q) (Finset.mem_univ p)
    have hterm : ∀ p : E × K,
        2 * w p * (N.vectorField (u s) p - N.vectorField (v s) p) ≤
          2 * (L : ℝ) * (w p * ∑ q : E × K, w q) := by
      intro p
      rcases le_total (u s p) (v s p) with hle | hge
      · have hw0 : w p = 0 := max_eq_left (sub_nonpos.mpr hle)
        simp [hw0]
      · have hum_eq : u s p = m p := (max_eq_left hge).symm
        obtain ⟨i, k⟩ := p
        rw [Unique.eq_default k] at hum_eq ⊢
        have hcoop : N.vectorField (u s) (i, default) ≤ N.vectorField m (i, default) :=
          nonFifo_vectorField_cooperative hlam hdem_lip hxu.1 hm_box.1 (fun q ↦ le_max_left _ _)
            hum_eq
        have hlip : N.vectorField m (i, default) - N.vectorField (v s) (i, default) ≤
            (L : ℝ) * ∑ q : E × K, w q := by
          have h1 := (Real.dist_eq _ _).symm.le.trans
            (dist_le_pi_dist (N.vectorField m) (N.vectorField (v s)) (i, default))
          have h2 := h1.trans (hL.dist_le_mul m hm_box (v s) hyv)
          exact (le_abs_self _).trans
            (h2.trans (mul_le_mul_of_nonneg_left hdist_mv L.coe_nonneg))
        have h2w : 0 ≤ 2 * w (i, default) := mul_nonneg zero_le_two (hw_nn _)
        calc 2 * w (i, default) *
              (N.vectorField (u s) (i, default) - N.vectorField (v s) (i, default))
            ≤ 2 * w (i, default) *
                (N.vectorField m (i, default) - N.vectorField (v s) (i, default)) :=
              mul_le_mul_of_nonneg_left (by linarith) h2w
          _ ≤ 2 * w (i, default) * ((L : ℝ) * ∑ q : E × K, w q) :=
              mul_le_mul_of_nonneg_left hlip h2w
          _ = 2 * (L : ℝ) * (w (i, default) * ∑ q : E × K, w q) := by ring
    have hsum_sq : (∑ p : E × K, w p) ^ 2 ≤
        (Fintype.card (E × K) : ℝ) * ∑ p : E × K, w p ^ 2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := w))
    rw [neg_neg]
    calc Efn' s
        ≤ ∑ p : E × K, 2 * (L : ℝ) * (w p * ∑ q : E × K, w q) :=
          Finset.sum_le_sum fun p _ ↦ hterm p
      _ = 2 * (L : ℝ) * (∑ p : E × K, w p) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_mul _ _ _, sq]
      _ ≤ 2 * (L : ℝ) * ((Fintype.card (E × K) : ℝ) * ∑ p : E × K, w p ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_sq (by positivity)
      _ = C * Efn s := by dsimp [C, Efn, w]; ring
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -C)
    hE_cont hE_deriv hE_le ⟨ht, le_rfl⟩
  have hE0 : Efn 0 = 0 := by
    simp only [Efn, u, v, semiflow_zero]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [max_eq_left (sub_nonpos.mpr (hxy₀ p)), sq, zero_mul]
  rw [hE0, zero_mul] at hcomp
  intro p
  have hp_sq : (max 0 (u t p - v t p)) ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun q _ ↦ sq_nonneg (max 0 (u t q - v t q)))
      (Finset.mem_univ p)).trans hcomp
  have hp0 : max 0 (u t p - v t p) = 0 := by nlinarith [le_max_left 0 (u t p - v t p)]
  linarith [le_max_right 0 (u t p - v t p)]

/-- **Global `ℓ₁`-nonexpansiveness of single-commodity non-FIFO MDFNs**: when `[Unique K]`, the
non-FIFO MDFN is `ℓ₁`-nonexpansive on the entire state space `M.stateSpace`. -/
theorem nonFifo_isL1NonexpansiveOn_stateSpace [Unique K] [DecidableEq V]
    {M : TransportationNetwork V E K} {lam : E × K → ℝ} (hlam : M.IsExogenousInflow lam)
    (hdem_lip : ∀ i k, IsLocallyLipschitzOnIci (M.demand i k)) :
    (M.nonFifoNetwork hlam hdem_lip).IsL1NonexpansiveOn M.stateSpace := by
  let N := M.nonFifoNetwork hlam hdem_lip
  have hsum_anti : ∀ u ∈ M.stateSpace, ∀ v ∈ M.stateSpace, u ≤ v → ∀ t ≥ (0 : ℝ),
      ∑ p : E × K, (N.semiflow t v p - N.semiflow t u p) ≤ ∑ p : E × K, (v p - u p) := by
    intro u hu v hv huv t ht
    let S : ℝ → ℝ := fun s ↦ ∑ p : E × K, (N.semiflow s v p - N.semiflow s u p)
    have hS_cont : ContinuousOn S (Icc 0 t) := by
      have hp (p : E × K) :
          ContinuousOn (fun s ↦ N.semiflow s v p - N.semiflow s u p) (Icc 0 t) :=
        ((continuous_apply p).comp_continuousOn
          ((N.continuousOn_semiflow_time hv).mono Icc_subset_Ici_self)).sub
          ((continuous_apply p).comp_continuousOn
            ((N.continuousOn_semiflow_time hu).mono Icc_subset_Ici_self))
      change ContinuousOn (fun s ↦ ∑ p : E × K, (N.semiflow s v p - N.semiflow s u p)) (Icc 0 t)
      fun_prop
    have hS_deriv : ∀ s ∈ interior (Icc 0 t),
        HasDerivWithinAt S ((∑ p, N.vectorField (N.semiflow s v) p) -
          ∑ p, N.vectorField (N.semiflow s u) p) (interior (Icc 0 t)) s := by
      intro s hs; rw [interior_Icc] at hs
      have h1 := HasDerivAt.fun_sum (u := (Finset.univ : Finset (E × K))) fun p _ ↦
        ((hasDerivAt_pi.mp (N.hasDerivAt_semiflow hv hs.1)) p).sub
          ((hasDerivAt_pi.mp (N.hasDerivAt_semiflow hu hs.1)) p)
      simpa [S, Finset.sum_sub_distrib] using h1.hasDerivWithinAt
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hS_cont hS_deriv
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hmono_s := nonFifo_semiflow_mono hlam hdem_lip hu hv huv hs.1.le
        exact sub_nonpos.mpr (sum_vectorField_antitone_of_le N
          (N.semiflow_mem_stateSpace hu hs.1.le) (N.semiflow_mem_stateSpace hv hs.1.le) hmono_s))
    simpa [S, semiflow_zero] using hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  rw [DynamicalFlowNetwork.isL1NonexpansiveOn_def]
  intro x hx y hy T _ _ t ht
  let z : E × K → ℝ := fun p ↦ max (x p) (y p)
  have hz_ss : z ∈ M.stateSpace := fun p ↦ le_max_of_le_left (hx p)
  have hxz : x ≤ z := fun p ↦ le_max_left _ _
  have hyz : y ≤ z := fun p ↦ le_max_right _ _
  have hxt_zt : N.semiflow t x ≤ N.semiflow t z :=
    nonFifo_semiflow_mono hlam hdem_lip hx hz_ss hxz ht.1
  have hyt_zt : N.semiflow t y ≤ N.semiflow t z :=
    nonFifo_semiflow_mono hlam hdem_lip hy hz_ss hyz ht.1
  have habs_split : ∀ a b c : ℝ, a ≤ c → b ≤ c → |b - a| ≤ (c - a) + (c - b) := by
    intro a b c hac hbc
    rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hba)]; linarith
  have habs_eq : ∀ a b : ℝ, (max a b - a) + (max a b - b) = |b - a| := by
    intro a b
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, abs_of_nonneg (sub_nonneg.mpr hab)]; ring
    · rw [max_eq_left hba, abs_of_nonpos (sub_nonpos.mpr hba)]; ring
  rw [l1Norm_def, l1Norm_def]
  calc ∑ p : E × K, |N.semiflow t y p - N.semiflow t x p|
      ≤ ∑ p : E × K, ((N.semiflow t z p - N.semiflow t x p) +
          (N.semiflow t z p - N.semiflow t y p)) :=
        Finset.sum_le_sum fun p _ ↦ habs_split _ _ _ (hxt_zt p) (hyt_zt p)
    _ = (∑ p : E × K, (N.semiflow t z p - N.semiflow t x p)) +
          ∑ p : E × K, (N.semiflow t z p - N.semiflow t y p) :=
        Finset.sum_add_distrib
    _ ≤ (∑ p : E × K, (z p - x p)) + ∑ p : E × K, (z p - y p) :=
        add_le_add (hsum_anti x hx z hz_ss hxz t ht.1) (hsum_anti y hy z hz_ss hyz t ht.1)
    _ = ∑ p : E × K, ((max (x p) (y p) - x p) + (max (x p) (y p) - y p)) :=
        (Finset.sum_add_distrib).symm
    _ = ∑ p : E × K, |y p - x p| := Finset.sum_congr rfl fun p _ ↦ habs_eq (x p) (y p)

/-- **Corollary 1**: in the single-commodity setting (`[Unique K]`), for every exogenous inflow
`lam ∈ M.stabilityRegion`, the free-flow equilibrium `x^* = M.freeFlowEquilibrium lam` of the
non-FIFO MDFN `M.nonFifoNetwork hlam hdem_lip` is globally asymptotically stable on
`M.stateSpace`. -/
theorem corollary1_nonFifo_globalAsymptoticStability [Unique K] [DecidableEq V] [DecidableEq E]
    {M : TransportationNetwork V E K} {lam : E × K → ℝ}
    (hlam : M.IsExogenousInflow lam)
    (hdem_lip : ∀ i k, IsLocallyLipschitzOnIci (M.demand i k))
    (hin : lam ∈ M.stabilityRegion) :
    (M.nonFifoNetwork hlam hdem_lip).maxNonexpansiveRadius (M.freeFlowEquilibrium lam) = ⊤ ∧
      (M.nonFifoNetwork hlam hdem_lip).IsGloballyAsymptoticallyStable
        (M.freeFlowEquilibrium lam) := by
  let N := M.nonFifoNetwork hlam hdem_lip
  let xStar := M.freeFlowEquilibrium lam
  have hnonexp_all : N.IsL1NonexpansiveOn M.stateSpace :=
    nonFifo_isL1NonexpansiveOn_stateSpace hlam hdem_lip
  have hrad_top : N.maxNonexpansiveRadius xStar = ⊤ := by
    rw [maxNonexpansiveRadius_def, sSup_eq_top]
    intro b hb
    obtain ⟨q, hbq, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    let δ : ℝ := (q : ℝ) + 1
    have hδ : 0 < δ := by positivity
    refine ⟨ENNReal.ofReal δ, ⟨δ, hδ, rfl, ?_⟩, ?_⟩
    · rw [N.isL1NonexpansiveOn_def]
      intro x hx y hy T hT _ t ht
      rw [M.mem_l1Ball_iff] at hx hy
      exact (N.isL1NonexpansiveOn_def _).mp hnonexp_all x hx.1 y hy.1 T hT
        (fun s hs ↦ ⟨N.semiflow_mem_stateSpace hx.1 hs.1, N.semiflow_mem_stateSpace hy.1 hs.1⟩)
        t ht
    · have hq_lt_δ : (q : ℝ) < δ := lt_add_one _
      exact hbq.trans
        (ENNReal.ofReal_coe_nnreal ▸ (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hq_lt_δ)
  have hin' : N.inflow ∈ M.stabilityRegion := by simpa [N] using hin
  obtain ⟨_, _, _, has, _, _, hattr_sub⟩ := N.theorem1_freeFlowStability hin'
  have has' : N.IsAsymptoticallyStable xStar := by simpa [N, xStar] using has
  have hattr_eq : N.regionOfAttraction xStar = M.stateSpace := by
    refine Subset.antisymm (fun _ hx ↦ (N.mem_regionOfAttraction_iff.mp hx).1) fun x hx ↦ ?_
    have hx' : x ∈ N.regionOfAttraction (M.freeFlowEquilibrium N.inflow) :=
      hattr_sub (M.mem_l1BallENNReal_iff.mpr ⟨hx, by
        rw [TransportationNetwork.nonFifoNetwork_inflow, hrad_top]; exact ENNReal.ofReal_lt_top⟩)
    simpa [N, xStar] using hx'
  exact ⟨hrad_top, N.isGloballyAsymptoticallyStable_def xStar |>.mpr
    ⟨(N.isAsymptoticallyStable_def xStar |>.mp has').1, hattr_eq⟩⟩

/-! ### 2. Corollary 2: Global asymptotic stability when the entire state space is free-flow -/

/-- **Corollary 2 (repaired)**: if `N.inflow ∈ M.stabilityRegion` and `M.freeFlowRegion =
M.stateSpace` (equivalently, `∑_{k, j} R_{ji}^{(k)} d_j^{(k)}(x_j^{(k)}) < s_i(∑_k x_i^{(k)})`
for every `x ∈ M.stateSpace` and `i ∉ M.graph.onRamps`), then `M.freeFlowRadius x^* = ⊤`,
`N.maxNonexpansiveRadius x^* = ⊤`, and `x^* = M.freeFlowEquilibrium N.inflow` is globally
asymptotically stable on `M.stateSpace`. -/
theorem corollary2_globalAsymptoticStability_of_freeFlow [DecidableEq V] [DecidableEq E]
    {M : TransportationNetwork V E K} (N : DynamicalFlowNetwork M)
    (hin : N.inflow ∈ M.stabilityRegion) (hff_all : M.freeFlowRegion = M.stateSpace) :
    M.freeFlowRadius (M.freeFlowEquilibrium N.inflow) = ⊤ ∧
      N.maxNonexpansiveRadius (M.freeFlowEquilibrium N.inflow) = ⊤ ∧
      N.IsGloballyAsymptoticallyStable (M.freeFlowEquilibrium N.inflow) := by
  let xStar := M.freeFlowEquilibrium N.inflow
  have hbar_top : M.freeFlowRadius xStar = ⊤ := by
    rw [TransportationNetwork.freeFlowRadius_def, hff_all, sdiff_self, image_empty, sInf_empty]
  obtain ⟨_, _, _, has, hrad_le, _, hattr_sub⟩ := N.theorem1_freeFlowStability hin
  have hstar_top : N.maxNonexpansiveRadius xStar = ⊤ := top_le_iff.mp (hbar_top ▸ hrad_le)
  have hattr_eq : N.regionOfAttraction xStar = M.stateSpace := by
    refine Subset.antisymm (fun _ hx ↦ (N.mem_regionOfAttraction_iff.mp hx).1) fun x hx ↦
      hattr_sub (M.mem_l1BallENNReal_iff.mpr ⟨hx, by rw [hstar_top]; exact ENNReal.ofReal_lt_top⟩)
  exact ⟨hbar_top, hstar_top, N.isGloballyAsymptoticallyStable_def xStar |>.mpr
    ⟨(N.isAsymptoticallyStable_def xStar |>.mp has).1, hattr_eq⟩⟩

end DynamicalFlowNetwork

end Corollaries

end Papers.arxiv_2508_17804
