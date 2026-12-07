module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhun Gou, Nan-Jing Huang, Jian-Hao Kang,
   Jen-Chih Yao, "Nash Equilibria of Noncooperative/Mixed Differential Games with Density
   Constraints in Infinite Dimensions", arXiv:2508.07623 (v2), https://arxiv.org/abs/2508.07623.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07623.NoncooperativeEquilibrium

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Operator Perturbation Theory for Infinite-Dimensional Differential Games

This module develops the block control operator curve, perturbed equilibrium and variational
inequality formulations on `U_ε^n`, perturbed game convergence conditions, and uniform operator-norm
convergence for backward operator solutions, noncooperative and mixed game operators, and payoff
drifts, together with eventual coercivity and negative definiteness, formalized in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_07623.blockControlCurve`,
  `Papers.arxiv_2508_07623.norm_controlOp_sub_le_norm_blockControlCurve`,
  `Papers.arxiv_2508_07623.IsPerturbedNNE`, `Papers.arxiv_2508_07623.IsPerturbedNNEVI`,
  `Papers.arxiv_2508_07623.IsPerturbedMNEVI`, `Papers.arxiv_2508_07623.TendstoPerturbedGame`,
  `Papers.arxiv_2508_07623.tendstoPerturbedGame_const`:
  block control operator curve `B(t) = [B_{ij}(t)]`, perturbed equilibrium and variational
  inequality problems on `U_ε^n`, and perturbed game convergence conditions.
- `Papers.arxiv_2508_07623.tendsto_backwardOperator_of_tendstoPerturbedGame`,
  `Papers.arxiv_2508_07623.tendsto_nneGameOperator_of_tendstoPerturbedGame`,
  `Papers.arxiv_2508_07623.tendsto_gamePayoffConst_of_tendstoPerturbedGame`,
  `Papers.arxiv_2508_07623.tendsto_mneGameOperator_of_tendstoPerturbedGame`,
  `Papers.arxiv_2508_07623.eventually_isCoerciveOperator_of_tendsto`,
  `Papers.arxiv_2508_07623.exists_nat_isCoerciveOperator_perturbed`:
  uniform operator-norm convergence of backward operator solutions `Y_{ik}`, game operators `P_k`
  and `P_k^{\mathrm{MNE}}`, payoff drifts `Q_k`, and eventual coercivity / negative definiteness.

## Source correspondence

Anchored to `Gou-2025_Cournot_game.tex` (`arXiv:2508.07623v2`):

- Section 3.2, Problem 3.3, Problem 3.4,
  Assumption 3.2, and Problem 4.2:
  `blockControlCurve`, `IsPerturbedNNE`, `IsPerturbedNNEVI`, `IsPerturbedMNEVI`,
  `TendstoPerturbedGame`.
- Lemma 3.2, Lemma 3.3, and Corollary 3.1:
  `tendsto_backwardOperator_of_tendstoPerturbedGame`,
  `tendsto_nneGameOperator_of_tendstoPerturbedGame`,
  `tendsto_gamePayoffConst_of_tendstoPerturbedGame`,
  `tendsto_mneGameOperator_of_tendstoPerturbedGame`,
  `eventually_isCoerciveOperator_of_tendsto`, `exists_nat_isCoerciveOperator_perturbed`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2508_07623

/-! ### Section 1: Block Control Curve, Perturbed Problems, and Convergence Assumptions -/

private lemma norm_marketCoord_le {a b : ℝ} {n : ℕ} (v : MarketL2 a b n) (i : Fin n) :
    ‖v i‖ ≤ ‖v‖ := by
  have hsq : ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖v k‖) (Finset.mem_univ i)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg v)).2

private lemma norm_marketL2_le_sum_norm {a b : ℝ} {n : ℕ} (v : MarketL2 a b n) :
    ‖v‖ ≤ ∑ i : Fin n, ‖v i‖ := by
  have hnonneg : 0 ≤ ∑ i : Fin n, ‖v i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (v i)
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin n, ‖v i‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg (v i)
  exact (abs_le_of_sq_le_sq' hsq hnonneg).2

private lemma norm_marketSingle_le {a b : ℝ} {n : ℕ} (j : Fin n) (η : SpatialL2 a b) :
    ‖(WithLp.toLp 2 (Pi.single j η) : MarketL2 a b n)‖ ≤ ‖η‖ := by
  have hsq : ‖(WithLp.toLp 2 (Pi.single j η) : MarketL2 a b n)‖ ^ 2 ≤ ‖η‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      change ‖(Pi.single j η : Fin n → SpatialL2 a b) k‖ ^ 2 = 0
      rw [Pi.single_eq_of_ne hkj, norm_zero, sq]
      ring
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg η)).2

/-- Continuous block control operator curve `B ∈ C([s, T], L(H^n))` assembled from the cross-market
control operators `B_{ij}(t) ∈ L(H)` via `(B(t) v)_i = ∑_j B_{ij}(t) v_j`. -/
@[expose]
noncomputable def blockControlCurve {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) :
    C(Icc s T, MarketL2 a b n →L[ℝ] MarketL2 a b n) :=
  ∑ i : Fin n, ∑ j : Fin n,
    ⟨fun t ↦
      (((PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin n ↦ SpatialL2 a b)).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin n ↦ SpatialL2 a b) i)).comp
        ((G.controlOp i j t).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ SpatialL2 a b) j)),
      ((isBoundedBilinearMap_comp (E := MarketL2 a b n) (F := SpatialL2 a b)
        (G := MarketL2 a b n)).continuous.comp
        (continuous_const.prodMk
          ((isBoundedBilinearMap_comp (E := MarketL2 a b n) (F := SpatialL2 a b)
            (G := SpatialL2 a b)).continuous.comp
            ((G.controlOp i j).continuous.prodMk continuous_const))))⟩

/-- Definitional unfolding of `blockControlCurve`. -/
theorem blockControlCurve_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) :
    blockControlCurve G =
      ∑ i : Fin n, ∑ j : Fin n,
        ⟨fun t ↦
          (((PiLp.continuousLinearEquiv 2 ℝ
            (fun _ : Fin n ↦ SpatialL2 a b)).symm.toContinuousLinearMap).comp
            (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin n ↦ SpatialL2 a b) i)).comp
            ((G.controlOp i j t).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ SpatialL2 a b) j)),
          ((isBoundedBilinearMap_comp (E := MarketL2 a b n) (F := SpatialL2 a b)
            (G := MarketL2 a b n)).continuous.comp
            (continuous_const.prodMk
              ((isBoundedBilinearMap_comp (E := MarketL2 a b n) (F := SpatialL2 a b)
                (G := SpatialL2 a b)).continuous.comp
                ((G.controlOp i j).continuous.prodMk continuous_const))))⟩ :=
  rfl

/-- Coordinatewise action `(B(t) v)_i = ∑_j B_{ij}(t) v_j` of `blockControlCurve G`. -/
@[simp, grind =]
theorem blockControlCurve_apply_coord {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (t : Icc s T) (v : MarketL2 a b n) (i : Fin n) :
    blockControlCurve G t v i = ∑ j : Fin n, G.controlOp i j t (v j) := by
  rw [blockControlCurve_def]
  change PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ SpatialL2 a b) i
    ((∑ x : Fin n, ∑ j : Fin n,
      (⟨fun τ ↦
        (((PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin n ↦ SpatialL2 a b)).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin n ↦ SpatialL2 a b) x)).comp
          ((G.controlOp x j τ).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ SpatialL2 a b) j)),
        ((isBoundedBilinearMap_comp (E := MarketL2 a b n) (F := SpatialL2 a b)
          (G := MarketL2 a b n)).continuous.comp
          (continuous_const.prodMk
            ((isBoundedBilinearMap_comp (E := MarketL2 a b n) (F := SpatialL2 a b)
              (G := SpatialL2 a b)).continuous.comp
              ((G.controlOp x j).continuous.prodMk continuous_const))))⟩ :
        C(Icc s T, MarketL2 a b n →L[ℝ] MarketL2 a b n))) t v) =
    ∑ j : Fin n, G.controlOp i j t (v j)
  simp only [ContinuousMap.sum_apply, sum_apply, map_sum, PiLp.proj_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (Pi.single i (G.controlOp i j t (v j)) : Fin n → SpatialL2 a b) i =
      G.controlOp i j t (v j)
    rw [Pi.single_eq_same]
  · intro k _ hki
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change (Pi.single k (G.controlOp k j t (v j)) : Fin n → SpatialL2 a b) i = 0
    rw [Pi.single_eq_of_ne (Ne.symm hki)]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Entrywise operator-curve norm bound controlled by the block operator-curve norm:
`‖G.controlOp i j - G'.controlOp i j‖ ≤ ‖blockControlCurve G - blockControlCurve G'‖`. -/
theorem norm_controlOp_sub_le_norm_blockControlCurve {a b s T : ℝ} {n : ℕ}
    (G G' : DifferentialGame a b s T n) (i j : Fin n) :
    ‖G.controlOp i j - G'.controlOp i j‖ ≤ ‖blockControlCurve G - blockControlCurve G'‖ := by
  have hcomp : CompactSpace (Icc s T) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun η ↦ ?_
  let w : MarketL2 a b n := WithLp.toLp 2 (Pi.single j η)
  have hcoord : ((blockControlCurve G - blockControlCurve G') t w) i =
      (G.controlOp i j - G'.controlOp i j) t η := by
    simp only [ContinuousMap.sub_apply, sub_apply, PiLp.sub_apply, blockControlCurve_apply_coord]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · change G.controlOp i j t ((Pi.single j η : Fin n → SpatialL2 a b) j) -
        G'.controlOp i j t ((Pi.single j η : Fin n → SpatialL2 a b) j) = _
      rw [Pi.single_eq_same]
    · intro k _ hkj
      change G.controlOp i k t ((Pi.single j η : Fin n → SpatialL2 a b) k) -
        G'.controlOp i k t ((Pi.single j η : Fin n → SpatialL2 a b) k) = 0
      rw [Pi.single_eq_of_ne hkj, map_zero, map_zero, sub_self]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  calc ‖(G.controlOp i j - G'.controlOp i j) t η‖
      = ‖((blockControlCurve G - blockControlCurve G') t w) i‖ := by rw [hcoord]
    _ ≤ ‖(blockControlCurve G - blockControlCurve G') t w‖ := norm_marketCoord_le _ i
    _ ≤ ‖(blockControlCurve G - blockControlCurve G') t‖ * ‖w‖ :=
        ((blockControlCurve G - blockControlCurve G') t).le_opNorm w
    _ ≤ ‖blockControlCurve G - blockControlCurve G'‖ * ‖η‖ :=
        mul_le_mul ((blockControlCurve G - blockControlCurve G').norm_coe_le_norm t)
          (norm_marketSingle_le j η) (norm_nonneg w) (norm_nonneg _)

/-- Perturbed noncooperative Nash equilibrium predicate on `perturbedMarketSet a b ε₁ ε₂`:
`v ∈ U_ε^n` and for every market `i`, almost everywhere where `0 < v_i(x)`, the market payoff
satisfies `⟪\widehat{V}_{ik}, v_i⟫_H ≤ \widehat{V}_{ik}(x)`. -/
@[expose]
def IsPerturbedNNE {a b s T : ℝ} {n : ℕ} (G_k : DifferentialGame a b s T n) (hsT : s ≤ T)
    (ε₁ : ℝ) (ε₂ : EuclideanSpace ℝ (Fin n)) (v : MarketL2 a b n) : Prop :=
  v ∈ perturbedMarketSet a b ε₁ ε₂ ∧
    ∀ i : Fin n, ∀ᵐ x ∂spatialMeasure a b,
      0 < v i x → ⟪marketPayoff G_k hsT v i, v i⟫ ≤ marketPayoff G_k hsT v i x

/-- Definitional unfolding of `IsPerturbedNNE`. -/
theorem isPerturbedNNE_def {a b s T : ℝ} {n : ℕ} (G_k : DifferentialGame a b s T n) (hsT : s ≤ T)
    (ε₁ : ℝ) (ε₂ : EuclideanSpace ℝ (Fin n)) (v : MarketL2 a b n) :
    IsPerturbedNNE G_k hsT ε₁ ε₂ v =
      (v ∈ perturbedMarketSet a b ε₁ ε₂ ∧
        ∀ i : Fin n, ∀ᵐ x ∂spatialMeasure a b,
          0 < v i x → ⟪marketPayoff G_k hsT v i, v i⟫ ≤ marketPayoff G_k hsT v i x) :=
  rfl

@[grind =]
theorem isPerturbedNNE_iff {a b s T : ℝ} {n : ℕ} {G_k : DifferentialGame a b s T n} {hsT : s ≤ T}
    {ε₁ : ℝ} {ε₂ : EuclideanSpace ℝ (Fin n)} {v : MarketL2 a b n} :
    IsPerturbedNNE G_k hsT ε₁ ε₂ v ↔
      v ∈ perturbedMarketSet a b ε₁ ε₂ ∧
        ∀ i : Fin n, ∀ᵐ x ∂spatialMeasure a b,
          0 < v i x → ⟪marketPayoff G_k hsT v i, v i⟫ ≤ marketPayoff G_k hsT v i x :=
  Iff.rfl

theorem isPerturbedNNE_zero_iff_isNNE {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (v : MarketL2 a b n) :
    IsPerturbedNNE G hsT 0 (0 : EuclideanSpace ℝ (Fin n)) v ↔ IsNNE G hsT v := by
  rw [isPerturbedNNE_iff (G_k := G), isNNE_iff (G := G), perturbedMarketSet_zero]

/-- Perturbed noncooperative variational inequality formulation on `perturbedMarketSet a b ε₁ ε₂`:
`v ∈ U_ε^n` and `0 ≤ ⟪P_k v + Q_k, Z - v⟫_{H^n}` for all `Z ∈ U_ε^n`. -/
@[expose]
def IsPerturbedNNEVI {a b s T : ℝ} {n : ℕ} (G_k : DifferentialGame a b s T n) (hsT : s ≤ T)
    (ε₁ : ℝ) (ε₂ : EuclideanSpace ℝ (Fin n)) (v : MarketL2 a b n) : Prop :=
  v ∈ perturbedMarketSet a b ε₁ ε₂ ∧
    ∀ Z ∈ perturbedMarketSet a b ε₁ ε₂,
      0 ≤ ⟪nneGameOperator G_k hsT v + gamePayoffConst G_k hsT, Z - v⟫

/-- Definitional unfolding of `IsPerturbedNNEVI`. -/
theorem isPerturbedNNEVI_def {a b s T : ℝ} {n : ℕ} (G_k : DifferentialGame a b s T n)
    (hsT : s ≤ T) (ε₁ : ℝ) (ε₂ : EuclideanSpace ℝ (Fin n)) (v : MarketL2 a b n) :
    IsPerturbedNNEVI G_k hsT ε₁ ε₂ v =
      (v ∈ perturbedMarketSet a b ε₁ ε₂ ∧
        ∀ Z ∈ perturbedMarketSet a b ε₁ ε₂,
          0 ≤ ⟪nneGameOperator G_k hsT v + gamePayoffConst G_k hsT, Z - v⟫) :=
  rfl

@[grind =]
theorem isPerturbedNNEVI_iff {a b s T : ℝ} {n : ℕ} {G_k : DifferentialGame a b s T n}
    {hsT : s ≤ T} {ε₁ : ℝ} {ε₂ : EuclideanSpace ℝ (Fin n)} {v : MarketL2 a b n} :
    IsPerturbedNNEVI G_k hsT ε₁ ε₂ v ↔
      v ∈ perturbedMarketSet a b ε₁ ε₂ ∧
        ∀ Z ∈ perturbedMarketSet a b ε₁ ε₂,
          0 ≤ ⟪nneGameOperator G_k hsT v + gamePayoffConst G_k hsT, Z - v⟫ :=
  Iff.rfl

theorem isPerturbedNNEVI_zero_iff_isNNEVI {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (v : MarketL2 a b n) :
    IsPerturbedNNEVI G hsT 0 (0 : EuclideanSpace ℝ (Fin n)) v ↔ IsNNEVI G hsT v := by
  rw [isPerturbedNNEVI_iff (G_k := G), isNNEVI_iff (G := G), perturbedMarketSet_zero]

/-- Equivalence between `IsPerturbedNNEVI` and `GameTheory.IsVariationalInequalitySol` on
`perturbedMarketSet a b ε₁ ε₂` for `z ↦ nneGameOperator G_k hsT z + gamePayoffConst G_k hsT`. -/
theorem isPerturbedNNEVI_iff_isVariationalInequalitySol {a b s T : ℝ} {n : ℕ}
    (G_k : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₁ : ℝ)
    (ε₂ : EuclideanSpace ℝ (Fin n)) (v : MarketL2 a b n) :
    IsPerturbedNNEVI G_k hsT ε₁ ε₂ v ↔
      GameTheory.IsVariationalInequalitySol (perturbedMarketSet a b ε₁ ε₂)
        (fun z ↦ nneGameOperator G_k hsT z + gamePayoffConst G_k hsT) v := by
  rw [isPerturbedNNEVI_iff (G_k := G_k), GameTheory.isVariationalInequalitySol_iff]

/-- At zero perturbation, `errataCounterexampleDensity` satisfies `IsPerturbedNNE` for the
`1`-coercive game `nneErrataCounterexampleGame`. -/
theorem isPerturbedNNE_errataCounterexampleDensity :
    IsPerturbedNNE nneErrataCounterexampleGame zero_le_one 0 0 errataCounterexampleDensity :=
  (isPerturbedNNE_zero_iff_isNNE nneErrataCounterexampleGame zero_le_one
    errataCounterexampleDensity).mpr isNNE_errataCounterexampleDensity

/-- At zero perturbation, `errataCounterexampleDensity` does not satisfy `IsPerturbedNNEVI`,
witnessing non-equivalence of `IsPerturbedNNE` and `IsPerturbedNNEVI`. -/
theorem not_isPerturbedNNEVI_errataCounterexampleDensity :
    ¬ IsPerturbedNNEVI nneErrataCounterexampleGame zero_le_one 0 0 errataCounterexampleDensity := by
  rw [isPerturbedNNEVI_zero_iff_isNNEVI, ← isComponentwiseNNEVI_iff_isNNEVI]
  exact not_isComponentwiseNNEVI_errataCounterexampleDensity

/-- Perturbed mixed Nash equilibrium variational inequality on `perturbedMarketSet a b ε₁ ε₂`:
`v ∈ U_ε^n` and `⟪P_k^{\mathrm{MNE}} v + Q_k, Z - v⟫_{H^n} ≤ 0` for all `Z ∈ U_ε^n`. -/
@[expose]
def IsPerturbedMNEVI {a b s T : ℝ} {n : ℕ} (G_k : DifferentialGame a b s T n) (hsT : s ≤ T)
    (ε₁ : ℝ) (ε₂ : EuclideanSpace ℝ (Fin n)) (v : MarketL2 a b n) : Prop :=
  v ∈ perturbedMarketSet a b ε₁ ε₂ ∧
    ∀ Z ∈ perturbedMarketSet a b ε₁ ε₂,
      ⟪mneGameOperator G_k hsT v + gamePayoffConst G_k hsT, Z - v⟫ ≤ 0

/-- Definitional unfolding of `IsPerturbedMNEVI`. -/
theorem isPerturbedMNEVI_def {a b s T : ℝ} {n : ℕ} (G_k : DifferentialGame a b s T n)
    (hsT : s ≤ T) (ε₁ : ℝ) (ε₂ : EuclideanSpace ℝ (Fin n)) (v : MarketL2 a b n) :
    IsPerturbedMNEVI G_k hsT ε₁ ε₂ v =
      (v ∈ perturbedMarketSet a b ε₁ ε₂ ∧
        ∀ Z ∈ perturbedMarketSet a b ε₁ ε₂,
          ⟪mneGameOperator G_k hsT v + gamePayoffConst G_k hsT, Z - v⟫ ≤ 0) :=
  rfl

@[grind =]
theorem isPerturbedMNEVI_iff {a b s T : ℝ} {n : ℕ} {G_k : DifferentialGame a b s T n}
    {hsT : s ≤ T} {ε₁ : ℝ} {ε₂ : EuclideanSpace ℝ (Fin n)} {v : MarketL2 a b n} :
    IsPerturbedMNEVI G_k hsT ε₁ ε₂ v ↔
      v ∈ perturbedMarketSet a b ε₁ ε₂ ∧
        ∀ Z ∈ perturbedMarketSet a b ε₁ ε₂,
          ⟪mneGameOperator G_k hsT v + gamePayoffConst G_k hsT, Z - v⟫ ≤ 0 :=
  Iff.rfl

theorem isPerturbedMNEVI_zero_iff_isMNEVI {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (v : MarketL2 a b n) :
    IsPerturbedMNEVI G hsT 0 (0 : EuclideanSpace ℝ (Fin n)) v ↔ IsMNEVI G hsT v := by
  rw [isPerturbedMNEVI_iff (G_k := G), isMNEVI_iff (G := G), perturbedMarketSet_zero]

/-- Equivalence between `IsPerturbedMNEVI` and `GameTheory.IsVariationalInequalitySol` on
`perturbedMarketSet a b ε₁ ε₂` for the negated affine operator
`z ↦ -(mneGameOperator G_k hsT z + gamePayoffConst G_k hsT)`. -/
theorem isPerturbedMNEVI_iff_isVariationalInequalitySol {a b s T : ℝ} {n : ℕ}
    (G_k : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₁ : ℝ)
    (ε₂ : EuclideanSpace ℝ (Fin n)) (v : MarketL2 a b n) :
    IsPerturbedMNEVI G_k hsT ε₁ ε₂ v ↔
      GameTheory.IsVariationalInequalitySol (perturbedMarketSet a b ε₁ ε₂)
        (fun z ↦ -(mneGameOperator G_k hsT z + gamePayoffConst G_k hsT)) v := by
  rw [isPerturbedMNEVI_iff, GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right' (forall_congr' fun Z ↦ imp_congr_right fun _ ↦ ?_)
  rw [inner_neg_left]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Perturbed differential game convergence conditions for a sequence `(G_seq k, ε₁ k, ε₂ k)`
approximating an unperturbed game `G`: uniform strict lower bound `min_k ε₁ k > -1`, vanishing
constraint perturbations `ε₁ k → 0` and `ε₂ k i → 0`, and norm convergence of all state, control,
drift, initial-demand, and payoff coefficients. -/
structure TendstoPerturbedGame {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (G_seq : ℕ → DifferentialGame a b s T n) (ε₁ : ℕ → ℝ)
    (ε₂ : ℕ → EuclideanSpace ℝ (Fin n)) : Prop where
  /-- Uniform lower bound strictly above `-1` for the integral-constraint perturbations `ε₁ k`. -/
  eps1_lower : ∃ c > -1, ∀ k : ℕ, c ≤ ε₁ k
  /-- Convergence `ε₁ k → 0` as `k → ∞`. -/
  tendsto_eps1 : Tendsto ε₁ atTop (𝓝 0)
  /-- Coordinatewise convergence `ε₂ k i → 0` as `k → ∞` for each market `i`. -/
  tendsto_eps2 : ∀ i : Fin n, Tendsto (fun k ↦ ε₂ k i) atTop (𝓝 0)
  /-- Operator-norm convergence `‖G_i - G_{ik}‖ → 0` of terminal payoff operators. -/
  tendsto_terminalPayoff : ∀ i : Fin n,
    Tendsto (fun k ↦ ‖G.terminalPayoff i - (G_seq k).terminalPayoff i‖) atTop (𝓝 0)
  /-- Uniform operator-norm convergence `‖A_i - A_{ik}‖ → 0` of state dynamics operators. -/
  tendsto_stateOp : ∀ i : Fin n,
    Tendsto (fun k ↦ ‖G.stateOp i - (G_seq k).stateOp i‖) atTop (𝓝 0)
  /-- Uniform block operator-norm convergence `‖B - B_k‖ → 0` of control operators. -/
  tendsto_blockControl :
    Tendsto (fun k ↦ ‖blockControlCurve G - blockControlCurve (G_seq k)‖) atTop (𝓝 0)
  /-- Norm convergence `‖ξ_i - ξ_{ik}‖ → 0` of initial demands. -/
  tendsto_initDemand : ∀ i : Fin n,
    Tendsto (fun k ↦ ‖G.initDemand i - (G_seq k).initDemand i‖) atTop (𝓝 0)
  /-- Uniform norm convergence `‖f_i - f_{ik}‖ → 0` of exogenous demand drifts. -/
  tendsto_drift : ∀ i : Fin n,
    Tendsto (fun k ↦ ‖G.drift i - (G_seq k).drift i‖) atTop (𝓝 0)
  /-- Norm convergence `‖α_i - α_{ik}‖ → 0` of baseline payoffs. -/
  tendsto_basePayoff : ∀ i : Fin n,
    Tendsto (fun k ↦ ‖G.basePayoff i - (G_seq k).basePayoff i‖) atTop (𝓝 0)
  /-- Uniform operator-norm convergence `‖E_i - E_{ik}‖ → 0` of running state payoff operators. -/
  tendsto_runningStatePayoff : ∀ i : Fin n,
    Tendsto (fun k ↦ ‖G.runningStatePayoff i - (G_seq k).runningStatePayoff i‖) atTop (𝓝 0)
  /-- Uniform operator-norm convergence `‖F_i - F_{ik}‖ → 0` of running control payoff operators. -/
  tendsto_runningControlPayoff : ∀ i : Fin n,
    Tendsto (fun k ↦ ‖G.runningControlPayoff i - (G_seq k).runningControlPayoff i‖) atTop (𝓝 0)

/-- Logical equivalence unfolding `TendstoPerturbedGame` into its conjunction of convergence
hypotheses. -/
theorem tendstoPerturbedGame_iff {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n}
    {G_seq : ℕ → DifferentialGame a b s T n} {ε₁ : ℕ → ℝ}
    {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)} :
    TendstoPerturbedGame G G_seq ε₁ ε₂ ↔
      (∃ c > -1, ∀ k : ℕ, c ≤ ε₁ k) ∧
      Tendsto ε₁ atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun k ↦ ε₂ k i) atTop (𝓝 0)) ∧
      (∀ i : Fin n,
        Tendsto (fun k ↦ ‖G.terminalPayoff i - (G_seq k).terminalPayoff i‖) atTop (𝓝 0)) ∧
      (∀ i : Fin n, Tendsto (fun k ↦ ‖G.stateOp i - (G_seq k).stateOp i‖) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ ‖blockControlCurve G - blockControlCurve (G_seq k)‖) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun k ↦ ‖G.initDemand i - (G_seq k).initDemand i‖) atTop (𝓝 0)) ∧
      (∀ i : Fin n, Tendsto (fun k ↦ ‖G.drift i - (G_seq k).drift i‖) atTop (𝓝 0)) ∧
      (∀ i : Fin n, Tendsto (fun k ↦ ‖G.basePayoff i - (G_seq k).basePayoff i‖) atTop (𝓝 0)) ∧
      (∀ i : Fin n,
        Tendsto (fun k ↦ ‖G.runningStatePayoff i - (G_seq k).runningStatePayoff i‖) atTop (𝓝 0)) ∧
      (∀ i : Fin n, Tendsto
        (fun k ↦ ‖G.runningControlPayoff i - (G_seq k).runningControlPayoff i‖) atTop (𝓝 0)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

/-- Entrywise control-operator convergence `‖B_{ij} - B_{ijk}‖ → 0` deduced from block control
convergence in `TendstoPerturbedGame`. -/
theorem TendstoPerturbedGame.tendsto_controlOp {a b s T : ℝ} {n : ℕ}
    {G : DifferentialGame a b s T n} {G_seq : ℕ → DifferentialGame a b s T n}
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)}
    (h : TendstoPerturbedGame G G_seq ε₁ ε₂) (i j : Fin n) :
    Tendsto (fun k ↦ ‖G.controlOp i j - (G_seq k).controlOp i j‖) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_controlOp_sub_le_norm_blockControlCurve G (G_seq k) i j) h.tendsto_blockControl

/-- The constant unperturbed sequence `(fun _ ↦ G, fun _ ↦ 0, fun _ ↦ 0)` satisfies
`TendstoPerturbedGame`, witnessing joint consistency of the perturbation assumptions for every
differential game `G`. -/
theorem tendstoPerturbedGame_const {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) :
    TendstoPerturbedGame G (fun _ ↦ G) (fun _ ↦ 0) (fun _ ↦ 0) where
  eps1_lower := ⟨0, by norm_num, fun _ ↦ le_rfl⟩
  tendsto_eps1 := tendsto_const_nhds
  tendsto_eps2 := fun _ ↦ by simp
  tendsto_terminalPayoff := fun _ ↦ by simp
  tendsto_stateOp := fun _ ↦ by simp
  tendsto_blockControl := by simp
  tendsto_initDemand := fun _ ↦ by simp
  tendsto_drift := fun _ ↦ by simp
  tendsto_basePayoff := fun _ ↦ by simp
  tendsto_runningStatePayoff := fun _ ↦ by simp
  tendsto_runningControlPayoff := fun _ ↦ by simp

/-! ### Section 2: Convergence of Backward Operators, Game Operators, and Eventual Coercivity -/

private lemma norm_backward_volterra_le {s T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (hsT : s ≤ T) (W : C(Icc s T, E)) {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hbound : ∀ t : Icc s T, ‖W t‖ ≤ δ + M * ∫ τ in (t : ℝ)..T, ‖iccExtend hsT W τ‖) :
    ‖W‖ ≤ 2 * Real.exp (2 * (M + 1) * (T - s)) * δ := by
  have hcomp : CompactSpace (Icc s T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hne : (univ : Set (Icc s T)).Nonempty := ⟨⟨s, left_mem_Icc.mpr hsT⟩, mem_univ _⟩
  let γ : ℝ := 2 * (M + 1)
  have hγ_pos : 0 < γ := by positivity
  let f : Icc s T → ℝ := fun t ↦ Real.exp (-γ * (T - (t : ℝ))) * ‖W t‖
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_subtype_val))).mul W.continuous.norm
  obtain ⟨t₀, -, ht₀_max⟩ := isCompact_univ.exists_isMaxOn hne hf_cont.continuousOn
  let S : ℝ := f t₀
  have hS_nonneg : 0 ≤ S := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hint_le : (∫ τ in (t₀ : ℝ)..T, ‖iccExtend hsT W τ‖) ≤
      S * (Real.exp (γ * (T - (t₀ : ℝ))) / γ) := by
    have hmono : ∫ τ in (t₀ : ℝ)..T, ‖iccExtend hsT W τ‖ ≤
        ∫ τ in (t₀ : ℝ)..T, S * Real.exp (γ * (T - τ)) := by
      refine intervalIntegral.integral_mono_on t₀.2.2
        ((continuous_iccExtend hsT W).norm.intervalIntegrable _ _)
        ((continuous_const.mul
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable _ _)
        fun τ hτ ↦ ?_
      have hmem : τ ∈ Icc s T := ⟨le_trans t₀.2.1 hτ.1, hτ.2⟩
      rw [iccExtend_of_mem hsT W hmem]
      have hmax : f ⟨τ, hmem⟩ ≤ S := ht₀_max (mem_univ _)
      have hexp : ‖W ⟨τ, hmem⟩‖ = Real.exp (γ * (T - τ)) * f ⟨τ, hmem⟩ := by
        dsimp only [f]
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf
        rw [Real.exp_zero, one_mul]
      rw [hexp, mul_comm S]
      exact mul_le_mul_of_nonneg_left hmax (Real.exp_nonneg _)
    have heval : (∫ τ in (t₀ : ℝ)..T, S * Real.exp (γ * (T - τ))) =
        S * ((Real.exp (γ * (T - (t₀ : ℝ))) - 1) / γ) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hprim : ∀ τ ∈ uIcc (t₀ : ℝ) T,
          HasDerivAt (fun r : ℝ ↦ -Real.exp (γ * (T - r)) / γ)
            (Real.exp (γ * (T - τ))) τ := by
        intro τ _
        have hd1 : HasDerivAt (fun r : ℝ ↦ γ * (T - r)) (-γ) τ := by
          have hd0 := ((hasDerivAt_const τ T).sub (hasDerivAt_id τ)).const_mul γ
          simpa using hd0
        have hd2 := hd1.exp.neg.div_const γ
        have heq : -(Real.exp (γ * (T - τ)) * -γ) / γ = Real.exp (γ * (T - τ)) := by
          field_simp [hγ_pos.ne']
        rwa [heq] at hd2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
      simp only [sub_self, mul_zero, Real.exp_zero]
      ring
    have hsub_le : (Real.exp (γ * (T - (t₀ : ℝ))) - 1) / γ ≤
        Real.exp (γ * (T - (t₀ : ℝ))) / γ :=
      div_le_div_of_nonneg_right (by linarith) hγ_pos.le
    exact hmono.trans (heval.le.trans (mul_le_mul_of_nonneg_left hsub_le hS_nonneg))
  have hS_bound : S ≤ 2 * δ := by
    have h1 : ‖W t₀‖ ≤ δ + M * (S * (Real.exp (γ * (T - (t₀ : ℝ))) / γ)) :=
      (hbound t₀).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_le hM))
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-γ * (T - (t₀ : ℝ))))
    have hexp_le_one : Real.exp (-γ * (T - (t₀ : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t₀.2.2])
    have hexp_cancel : Real.exp (-γ * (T - (t₀ : ℝ))) *
        (δ + M * (S * (Real.exp (γ * (T - (t₀ : ℝ))) / γ))) =
        Real.exp (-γ * (T - (t₀ : ℝ))) * δ + (M / γ) * S := by
      have hmul_exp : Real.exp (-γ * (T - (t₀ : ℝ))) * Real.exp (γ * (T - (t₀ : ℝ))) = 1 := by
        rw [← Real.exp_add]
        ring_nf
        exact Real.exp_zero
      calc Real.exp (-γ * (T - (t₀ : ℝ))) * (δ + M * (S * (Real.exp (γ * (T - (t₀ : ℝ))) / γ)))
          = Real.exp (-γ * (T - (t₀ : ℝ))) * δ +
              (Real.exp (-γ * (T - (t₀ : ℝ))) * Real.exp (γ * (T - (t₀ : ℝ)))) *
                ((M / γ) * S) := by ring
        _ = Real.exp (-γ * (T - (t₀ : ℝ))) * δ + (M / γ) * S := by rw [hmul_exp, one_mul]
    have hMγ : M / γ ≤ 1 / 2 := by
      rw [div_le_iff₀ hγ_pos]
      dsimp only [γ]
      linarith
    have h3 : S ≤ δ + (1 / 2) * S := by
      calc S = Real.exp (-γ * (T - (t₀ : ℝ))) * ‖W t₀‖ := rfl
        _ ≤ Real.exp (-γ * (T - (t₀ : ℝ))) * δ + (M / γ) * S := h2.trans_eq hexp_cancel
        _ ≤ 1 * δ + (1 / 2) * S :=
            add_le_add (mul_le_mul_of_nonneg_right hexp_le_one hδ)
              (mul_le_mul_of_nonneg_right hMγ hS_nonneg)
        _ = δ + (1 / 2) * S := by ring
    linarith
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  have hexp_t : ‖W t‖ = Real.exp (γ * (T - (t : ℝ))) * f t := by
    dsimp only [f]
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
    rw [Real.exp_zero, one_mul]
  have hexp_mono : Real.exp (γ * (T - (t : ℝ))) ≤ Real.exp (γ * (T - s)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left t.2.1 T) hγ_pos.le)
  calc ‖W t‖ = Real.exp (γ * (T - (t : ℝ))) * f t := hexp_t
    _ ≤ Real.exp (γ * (T - s)) * S :=
        mul_le_mul hexp_mono (ht₀_max (mem_univ _)) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
          (Real.exp_nonneg _)
    _ ≤ Real.exp (γ * (T - s)) * (2 * δ) :=
        mul_le_mul_of_nonneg_left hS_bound (Real.exp_nonneg _)
    _ = 2 * Real.exp (2 * (M + 1) * (T - s)) * δ := by
        dsimp only [γ]
        ring

private lemma norm_backwardOperator_le {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (i : Fin n) :
    ‖backwardOperator G hsT i‖ ≤
      2 * Real.exp (2 * (‖G.stateOp i‖ + 1) * (T - s)) *
        (‖G.terminalPayoff i‖ + (T - s) * ‖G.runningStatePayoff i‖) := by
  have hcomp : CompactSpace (Icc s T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Y := backwardOperator G hsT i
  have hδ : 0 ≤ ‖G.terminalPayoff i‖ + (T - s) * ‖G.runningStatePayoff i‖ :=
    add_nonneg (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr hsT) (norm_nonneg _))
  refine norm_backward_volterra_le hsT Y hδ (norm_nonneg (G.stateOp i)) fun t ↦ ?_
  let yaCurve : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b) :=
    ⟨fun τ ↦ (Y τ).comp (G.stateOp i τ),
      (isBoundedBilinearMap_comp (E := SpatialL2 a b) (F := SpatialL2 a b)
        (G := SpatialL2 a b)).continuous.comp (Y.continuous.prodMk (G.stateOp i).continuous)⟩
  have hdrift : backwardDriftCurve G i Y = G.runningStatePayoff i + yaCurve := by
    ext τ
    rfl
  have heq := backwardOperator_eq G hsT i t
  rw [hdrift, iccIntegral_add] at heq
  have hE : ‖iccIntegral hsT (G.runningStatePayoff i) t T‖ ≤ (T - s) * ‖G.runningStatePayoff i‖ :=
    (norm_iccIntegral_le_mul_norm hsT (G.runningStatePayoff i) t.2.2).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left t.2.1 T) (norm_nonneg _))
  have hYA : ‖iccIntegral hsT yaCurve t T‖ ≤
      ‖G.stateOp i‖ * ∫ τ in (t : ℝ)..T, ‖iccExtend hsT Y τ‖ := by
    calc ‖iccIntegral hsT yaCurve t T‖
        ≤ ∫ τ in (t : ℝ)..T, ‖iccExtend hsT yaCurve τ‖ :=
          norm_iccIntegral_le_integral_norm hsT yaCurve t.2.2
      _ ≤ ∫ τ in (t : ℝ)..T, ‖G.stateOp i‖ * ‖iccExtend hsT Y τ‖ := by
          refine intervalIntegral.integral_mono_on t.2.2
            ((continuous_iccExtend hsT yaCurve).norm.intervalIntegrable _ _)
            ((continuous_const.mul (continuous_iccExtend hsT Y).norm).intervalIntegrable _ _)
            fun τ hτ ↦ ?_
          have hmem : τ ∈ Icc s T := ⟨le_trans t.2.1 hτ.1, hτ.2⟩
          rw [iccExtend_of_mem hsT yaCurve hmem, iccExtend_of_mem hsT Y hmem]
          calc ‖(Y ⟨τ, hmem⟩).comp (G.stateOp i ⟨τ, hmem⟩)‖
              ≤ ‖Y ⟨τ, hmem⟩‖ * ‖G.stateOp i ⟨τ, hmem⟩‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖Y ⟨τ, hmem⟩‖ * ‖G.stateOp i‖ :=
                mul_le_mul_of_nonneg_left ((G.stateOp i).norm_coe_le_norm ⟨τ, hmem⟩)
                  (norm_nonneg _)
            _ = ‖G.stateOp i‖ * ‖Y ⟨τ, hmem⟩‖ := mul_comm _ _
      _ = ‖G.stateOp i‖ * ∫ τ in (t : ℝ)..T, ‖iccExtend hsT Y τ‖ :=
          intervalIntegral.integral_const_mul _ _
  calc ‖Y t‖
      = ‖G.terminalPayoff i +
          (iccIntegral hsT (G.runningStatePayoff i) t T + iccIntegral hsT yaCurve t T)‖ :=
        congrArg norm heq
    _ ≤ ‖G.terminalPayoff i‖ +
          ‖iccIntegral hsT (G.runningStatePayoff i) t T + iccIntegral hsT yaCurve t T‖ :=
        norm_add_le _ _
    _ ≤ ‖G.terminalPayoff i‖ +
          (‖iccIntegral hsT (G.runningStatePayoff i) t T‖ + ‖iccIntegral hsT yaCurve t T‖) :=
        add_le_add le_rfl (norm_add_le _ _)
    _ ≤ ‖G.terminalPayoff i‖ +
          ((T - s) * ‖G.runningStatePayoff i‖ +
            ‖G.stateOp i‖ * ∫ τ in (t : ℝ)..T, ‖iccExtend hsT Y τ‖) :=
        add_le_add le_rfl (add_le_add hE hYA)
    _ = (‖G.terminalPayoff i‖ + (T - s) * ‖G.runningStatePayoff i‖) +
          ‖G.stateOp i‖ * ∫ τ in (t : ℝ)..T, ‖iccExtend hsT Y τ‖ := by ring

private lemma norm_backwardOperator_sub_le {a b s T : ℝ} {n : ℕ}
    (G G' : DifferentialGame a b s T n) (hsT : s ≤ T) (i : Fin n) :
    ‖backwardOperator G hsT i - backwardOperator G' hsT i‖ ≤
      2 * Real.exp (2 * (‖G.stateOp i‖ + 1) * (T - s)) *
        (‖G.terminalPayoff i - G'.terminalPayoff i‖ +
          (T - s) * (‖G.runningStatePayoff i - G'.runningStatePayoff i‖ +
            ‖backwardOperator G' hsT i‖ * ‖G.stateOp i - G'.stateOp i‖)) := by
  have hcomp : CompactSpace (Icc s T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Y := backwardOperator G hsT i
  let Y' := backwardOperator G' hsT i
  let W := Y - Y'
  let δ : ℝ := ‖G.terminalPayoff i - G'.terminalPayoff i‖ +
    (T - s) * (‖G.runningStatePayoff i - G'.runningStatePayoff i‖ +
      ‖Y'‖ * ‖G.stateOp i - G'.stateOp i‖)
  have hδ : 0 ≤ δ := by
    dsimp only [δ]
    positivity [sub_nonneg.mpr hsT]
  refine norm_backward_volterra_le hsT W hδ (norm_nonneg (G.stateOp i)) fun t ↦ ?_
  let errCurve : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b) :=
    (G.runningStatePayoff i - G'.runningStatePayoff i) +
      ⟨fun τ ↦ (Y' τ).comp ((G.stateOp i - G'.stateOp i) τ),
        (isBoundedBilinearMap_comp (E := SpatialL2 a b) (F := SpatialL2 a b)
          (G := SpatialL2 a b)).continuous.comp
          (Y'.continuous.prodMk (G.stateOp i - G'.stateOp i).continuous)⟩
  let waCurve : C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b) :=
    ⟨fun τ ↦ (W τ).comp (G.stateOp i τ),
      (isBoundedBilinearMap_comp (E := SpatialL2 a b) (F := SpatialL2 a b)
        (G := SpatialL2 a b)).continuous.comp (W.continuous.prodMk (G.stateOp i).continuous)⟩
  have hWt : W t = (G.terminalPayoff i - G'.terminalPayoff i) +
      (iccIntegral hsT errCurve t T + iccIntegral hsT waCurve t T) := by
    change Y t - Y' t = _
    rw [backwardOperator_eq G hsT i t, backwardOperator_eq G' hsT i t,
      add_sub_add_comm, ← iccIntegral_sub, ← iccIntegral_add]
    congr 2
    refine ContinuousMap.ext fun τ ↦ ?_
    refine ContinuousLinearMap.ext fun η ↦ ?_
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, backwardDriftCurve_apply,
      errCurve, waCurve, W, ContinuousMap.coe_mk, add_apply, sub_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    abel
  have herr_norm : ‖errCurve‖ ≤
      ‖G.runningStatePayoff i - G'.runningStatePayoff i‖ +
        ‖Y'‖ * ‖G.stateOp i - G'.stateOp i‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun τ ↦ ?_
    calc ‖(Y' τ).comp ((G.stateOp i - G'.stateOp i) τ)‖
        ≤ ‖Y' τ‖ * ‖(G.stateOp i - G'.stateOp i) τ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Y'‖ * ‖G.stateOp i - G'.stateOp i‖ :=
          mul_le_mul (Y'.norm_coe_le_norm τ) ((G.stateOp i - G'.stateOp i).norm_coe_le_norm τ)
            (norm_nonneg _) (norm_nonneg _)
  have herr_int : ‖iccIntegral hsT errCurve t T‖ ≤
      (T - s) * (‖G.runningStatePayoff i - G'.runningStatePayoff i‖ +
        ‖Y'‖ * ‖G.stateOp i - G'.stateOp i‖) := by
    calc ‖iccIntegral hsT errCurve t T‖
        ≤ (T - (t : ℝ)) * ‖errCurve‖ := norm_iccIntegral_le_mul_norm hsT errCurve t.2.2
      _ ≤ (T - s) * (‖G.runningStatePayoff i - G'.runningStatePayoff i‖ +
            ‖Y'‖ * ‖G.stateOp i - G'.stateOp i‖) :=
          mul_le_mul (sub_le_sub_left t.2.1 T) herr_norm (norm_nonneg _) (sub_nonneg.mpr hsT)
  have hwa_int : ‖iccIntegral hsT waCurve t T‖ ≤
      ‖G.stateOp i‖ * ∫ τ in (t : ℝ)..T, ‖iccExtend hsT W τ‖ := by
    calc ‖iccIntegral hsT waCurve t T‖
        ≤ ∫ τ in (t : ℝ)..T, ‖iccExtend hsT waCurve τ‖ :=
          norm_iccIntegral_le_integral_norm hsT waCurve t.2.2
      _ ≤ ∫ τ in (t : ℝ)..T, ‖G.stateOp i‖ * ‖iccExtend hsT W τ‖ := by
          refine intervalIntegral.integral_mono_on t.2.2
            ((continuous_iccExtend hsT waCurve).norm.intervalIntegrable _ _)
            ((continuous_const.mul (continuous_iccExtend hsT W).norm).intervalIntegrable _ _)
            fun τ hτ ↦ ?_
          have hmem : τ ∈ Icc s T := ⟨le_trans t.2.1 hτ.1, hτ.2⟩
          rw [iccExtend_of_mem hsT waCurve hmem, iccExtend_of_mem hsT W hmem]
          calc ‖(W ⟨τ, hmem⟩).comp (G.stateOp i ⟨τ, hmem⟩)‖
              ≤ ‖W ⟨τ, hmem⟩‖ * ‖G.stateOp i ⟨τ, hmem⟩‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖W ⟨τ, hmem⟩‖ * ‖G.stateOp i‖ :=
                mul_le_mul_of_nonneg_left ((G.stateOp i).norm_coe_le_norm ⟨τ, hmem⟩)
                  (norm_nonneg _)
            _ = ‖G.stateOp i‖ * ‖W ⟨τ, hmem⟩‖ := mul_comm _ _
      _ = ‖G.stateOp i‖ * ∫ τ in (t : ℝ)..T, ‖iccExtend hsT W τ‖ :=
          intervalIntegral.integral_const_mul _ _
  calc ‖W t‖
      ≤ ‖G.terminalPayoff i - G'.terminalPayoff i‖ +
          (‖iccIntegral hsT errCurve t T‖ + ‖iccIntegral hsT waCurve t T‖) := by
        rw [hWt]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ‖G.terminalPayoff i - G'.terminalPayoff i‖ +
          ((T - s) * (‖G.runningStatePayoff i - G'.runningStatePayoff i‖ +
            ‖Y'‖ * ‖G.stateOp i - G'.stateOp i‖) +
            ‖G.stateOp i‖ * ∫ τ in (t : ℝ)..T, ‖iccExtend hsT W τ‖) :=
        add_le_add le_rfl (add_le_add herr_int hwa_int)
    _ = δ + ‖G.stateOp i‖ * ∫ τ in (t : ℝ)..T, ‖iccExtend hsT W τ‖ := by
        dsimp only [δ]
        ring

lemma tendsto_zero_mul_of_eventually_bounded {f g : ℕ → ℝ} {B : ℝ}
    (hf_nonneg : ∀ k, 0 ≤ f k) (hf_le : ∀ᶠ k in atTop, f k ≤ B)
    (hg_nonneg : ∀ k, 0 ≤ g k) (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun k ↦ f k * g k) atTop (𝓝 0) := by
  have hB : 0 ≤ max B 0 := le_max_right B 0
  have h1 : ∀ᶠ k in atTop, 0 ≤ f k * g k :=
    Eventually.of_forall fun k ↦ mul_nonneg (hf_nonneg k) (hg_nonneg k)
  have h2 : ∀ᶠ k in atTop, f k * g k ≤ max B 0 * g k := by
    filter_upwards [hf_le] with k hk
    exact mul_le_mul_of_nonneg_right (hk.trans (le_max_left B 0)) (hg_nonneg k)
  have hlim : Tendsto (fun k ↦ max B 0 * g k) atTop (𝓝 0) := by
    simpa using hg_lim.const_mul (max B 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim h1 h2

lemma eventually_norm_le_of_tendsto_sub {E : Type*} [SeminormedAddCommGroup E]
    (x : E) (x_seq : ℕ → E) (h : Tendsto (fun k ↦ ‖x - x_seq k‖) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ‖x_seq k‖ ≤ ‖x‖ + 1 := by
  filter_upwards [h.eventually (gt_mem_nhds one_pos)] with k hk
  have htri : ‖x_seq k‖ ≤ ‖x‖ + ‖x - x_seq k‖ := by
    calc ‖x_seq k‖ = ‖x - (x - x_seq k)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖x‖ + ‖x - x_seq k‖ := norm_sub_le _ _
  linarith

/-- Uniform convergence `‖Y_i - Y_{ik}‖ → 0` in `C([s, T], L(H))` of the backward operator
solutions under `TendstoPerturbedGame`. -/
theorem tendsto_backwardOperator_of_tendstoPerturbedGame {a b s T : ℝ} {n : ℕ}
    {G : DifferentialGame a b s T n} {G_seq : ℕ → DifferentialGame a b s T n}
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hsT : s ≤ T)
    (hG : TendstoPerturbedGame G G_seq ε₁ ε₂) (i : Fin n) :
    Tendsto (fun k ↦ ‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖)
      atTop (𝓝 0) := by
  have hev_A := eventually_norm_le_of_tendsto_sub (G.stateOp i) (fun k ↦ (G_seq k).stateOp i)
    (hG.tendsto_stateOp i)
  have hev_G := eventually_norm_le_of_tendsto_sub (G.terminalPayoff i)
    (fun k ↦ (G_seq k).terminalPayoff i) (hG.tendsto_terminalPayoff i)
  have hev_E := eventually_norm_le_of_tendsto_sub (G.runningStatePayoff i)
    (fun k ↦ (G_seq k).runningStatePayoff i) (hG.tendsto_runningStatePayoff i)
  let B_Y : ℝ := 2 * Real.exp (2 * ((‖G.stateOp i‖ + 1) + 1) * (T - s)) *
    ((‖G.terminalPayoff i‖ + 1) + (T - s) * (‖G.runningStatePayoff i‖ + 1))
  have hev_Y : ∀ᶠ k in atTop, ‖backwardOperator (G_seq k) hsT i‖ ≤ B_Y := by
    filter_upwards [hev_A, hev_G, hev_E] with k hkA hkG hkE
    have hexp_le : Real.exp (2 * (‖(G_seq k).stateOp i‖ + 1) * (T - s)) ≤
        Real.exp (2 * ((‖G.stateOp i‖ + 1) + 1) * (T - s)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hsT))
    have hfac_le : ‖(G_seq k).terminalPayoff i‖ + (T - s) * ‖(G_seq k).runningStatePayoff i‖ ≤
        (‖G.terminalPayoff i‖ + 1) + (T - s) * (‖G.runningStatePayoff i‖ + 1) :=
      add_le_add hkG (mul_le_mul_of_nonneg_left hkE (sub_nonneg.mpr hsT))
    refine (norm_backwardOperator_le (G_seq k) hsT i).trans ?_
    dsimp only [B_Y]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le zero_le_two) hfac_le
      (add_nonneg (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr hsT) (norm_nonneg _)))
      (by positivity)
  have hprod_lim : Tendsto
      (fun k ↦ ‖backwardOperator (G_seq k) hsT i‖ * ‖G.stateOp i - (G_seq k).stateOp i‖)
      atTop (𝓝 0) :=
    tendsto_zero_mul_of_eventually_bounded (fun _ ↦ norm_nonneg _) hev_Y
      (fun _ ↦ norm_nonneg _) (hG.tendsto_stateOp i)
  let C_exp : ℝ := 2 * Real.exp (2 * (‖G.stateOp i‖ + 1) * (T - s))
  have hrhs_lim : Tendsto
      (fun k ↦ C_exp * (‖G.terminalPayoff i - (G_seq k).terminalPayoff i‖ +
        (T - s) * (‖G.runningStatePayoff i - (G_seq k).runningStatePayoff i‖ +
          ‖backwardOperator (G_seq k) hsT i‖ * ‖G.stateOp i - (G_seq k).stateOp i‖)))
      atTop (𝓝 0) := by
    have hsum := (hG.tendsto_terminalPayoff i).add
      (((hG.tendsto_runningStatePayoff i).add hprod_lim).const_mul (T - s))
    simpa using hsum.const_mul C_exp
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_backwardOperator_sub_le G (G_seq k) hsT i) hrhs_lim

lemma tendsto_fin_sum_zero {n : ℕ} (f : Fin n → ℕ → ℝ)
    (hf : ∀ i : Fin n, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin n, f i k) atTop (𝓝 0) := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [Fin.sum_univ_succ]
    simpa using (hf 0).add (ih (fun i ↦ f i.succ) fun i ↦ hf i.succ)

/-- Operator-norm convergence `‖P - P_k‖_{L(H^n)} → 0` of the noncooperative game operators under
`TendstoPerturbedGame`. -/
theorem tendsto_nneGameOperator_of_tendstoPerturbedGame {a b s T : ℝ} {n : ℕ}
    {G : DifferentialGame a b s T n} {G_seq : ℕ → DifferentialGame a b s T n}
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hsT : s ≤ T)
    (hG : TendstoPerturbedGame G G_seq ε₁ ε₂) :
    Tendsto (fun k ↦ ‖nneGameOperator G hsT - nneGameOperator (G_seq k) hsT‖) atTop (𝓝 0) := by
  have hcomp : CompactSpace (Icc s T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let c : Fin n → ℕ → ℝ := fun i k ↦
    (T - s) * ((∑ j : Fin n,
      (‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖ * ‖G.controlOp i j‖ +
        ‖backwardOperator (G_seq k) hsT i‖ * ‖G.controlOp i j - (G_seq k).controlOp i j‖)) +
      ‖G.runningControlPayoff i - (G_seq k).runningControlPayoff i‖)
  have hbound : ∀ k : ℕ,
      ‖nneGameOperator G hsT - nneGameOperator (G_seq k) hsT‖ ≤ ∑ i : Fin n, c i k := by
    intro k
    have hc_nonneg : 0 ≤ ∑ i : Fin n, c i k := by
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr hsT) (add_nonneg ?_
        (norm_nonneg _))
      exact Finset.sum_nonneg fun j _ ↦ by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hc_nonneg fun u ↦ ?_
    calc ‖(nneGameOperator G hsT - nneGameOperator (G_seq k) hsT) u‖
        ≤ ∑ i : Fin n, ‖((nneGameOperator G hsT - nneGameOperator (G_seq k) hsT) u) i‖ :=
          norm_marketL2_le_sum_norm _
      _ ≤ ∑ i : Fin n, c i k * ‖u‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [sub_apply, PiLp.sub_apply, nneGameOperator_apply_coord,
            nneGameOperator_apply_coord, add_sub_add_comm, ← Finset.sum_sub_distrib,
            ← iccIntegral_sub]
          have hF : ‖iccIntegral hsT
              ((⟨fun t ↦ G.runningControlPayoff i t (u i), by fun_prop⟩ :
                  C(Icc s T, SpatialL2 a b)) -
                ⟨fun t ↦ (G_seq k).runningControlPayoff i t (u i), by fun_prop⟩) s T‖ ≤
              (T - s) * (‖G.runningControlPayoff i - (G_seq k).runningControlPayoff i‖ * ‖u‖) := by
            refine (norm_iccIntegral_le_of_subinterval hsT _ le_rfl hsT le_rfl
              fun t _ _ ↦ ?_)
            change ‖(G.runningControlPayoff i - (G_seq k).runningControlPayoff i) t (u i)‖ ≤ _
            calc ‖(G.runningControlPayoff i - (G_seq k).runningControlPayoff i) t (u i)‖
                ≤ ‖(G.runningControlPayoff i - (G_seq k).runningControlPayoff i) t‖ * ‖u i‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ ‖G.runningControlPayoff i - (G_seq k).runningControlPayoff i‖ * ‖u‖ :=
                  mul_le_mul ((G.runningControlPayoff i -
                    (G_seq k).runningControlPayoff i).norm_coe_le_norm t)
                    (norm_marketCoord_le u i) (norm_nonneg _) (norm_nonneg _)
          have hYB : ∀ j : Fin n, ‖iccIntegral hsT
              ⟨fun t ↦ backwardOperator G hsT i t (G.controlOp i j t (u j)), by fun_prop⟩ s T -
              iccIntegral hsT
              ⟨fun t ↦ backwardOperator (G_seq k) hsT i t ((G_seq k).controlOp i j t (u j)),
                by fun_prop⟩ s T‖ ≤
              (T - s) * ((‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖ *
                ‖G.controlOp i j‖ +
                ‖backwardOperator (G_seq k) hsT i‖ *
                  ‖G.controlOp i j - (G_seq k).controlOp i j‖) * ‖u‖) := by
            intro j
            rw [← iccIntegral_sub]
            refine norm_iccIntegral_le_of_subinterval hsT _ le_rfl hsT le_rfl fun t _ _ ↦ ?_
            have hsplit : backwardOperator G hsT i t (G.controlOp i j t (u j)) -
                backwardOperator (G_seq k) hsT i t ((G_seq k).controlOp i j t (u j)) =
                (backwardOperator G hsT i - backwardOperator (G_seq k) hsT i) t
                  (G.controlOp i j t (u j)) +
                backwardOperator (G_seq k) hsT i t
                  ((G.controlOp i j - (G_seq k).controlOp i j) t (u j)) := by
              simp only [ContinuousMap.sub_apply, sub_apply, map_sub]
              abel
            change ‖backwardOperator G hsT i t (G.controlOp i j t (u j)) -
                backwardOperator (G_seq k) hsT i t ((G_seq k).controlOp i j t (u j))‖ ≤ _
            rw [hsplit]
            have h1 : ‖(backwardOperator G hsT i - backwardOperator (G_seq k) hsT i) t
                (G.controlOp i j t (u j))‖ ≤
                ‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖ *
                  ‖G.controlOp i j‖ * ‖u‖ := by
              calc ‖(backwardOperator G hsT i - backwardOperator (G_seq k) hsT i) t
                    (G.controlOp i j t (u j))‖
                  ≤ ‖(backwardOperator G hsT i - backwardOperator (G_seq k) hsT i) t‖ *
                      ‖G.controlOp i j t (u j)‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ ‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖ *
                      (‖G.controlOp i j t‖ * ‖u j‖) :=
                    mul_le_mul ((backwardOperator G hsT i -
                      backwardOperator (G_seq k) hsT i).norm_coe_le_norm t)
                      (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (norm_nonneg _)
                _ ≤ ‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖ *
                      (‖G.controlOp i j‖ * ‖u‖) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul ((G.controlOp i j).norm_coe_le_norm t) (norm_marketCoord_le u j)
                        (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
                _ = ‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖ *
                      ‖G.controlOp i j‖ * ‖u‖ := by ring
            have h2 : ‖backwardOperator (G_seq k) hsT i t
                ((G.controlOp i j - (G_seq k).controlOp i j) t (u j))‖ ≤
                ‖backwardOperator (G_seq k) hsT i‖ *
                  ‖G.controlOp i j - (G_seq k).controlOp i j‖ * ‖u‖ := by
              calc ‖backwardOperator (G_seq k) hsT i t
                    ((G.controlOp i j - (G_seq k).controlOp i j) t (u j))‖
                  ≤ ‖backwardOperator (G_seq k) hsT i t‖ *
                      ‖(G.controlOp i j - (G_seq k).controlOp i j) t (u j)‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ ‖backwardOperator (G_seq k) hsT i‖ *
                      (‖(G.controlOp i j - (G_seq k).controlOp i j) t‖ * ‖u j‖) :=
                    mul_le_mul ((backwardOperator (G_seq k) hsT i).norm_coe_le_norm t)
                      (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (norm_nonneg _)
                _ ≤ ‖backwardOperator (G_seq k) hsT i‖ *
                      (‖G.controlOp i j - (G_seq k).controlOp i j‖ * ‖u‖) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul ((G.controlOp i j - (G_seq k).controlOp i j).norm_coe_le_norm t)
                        (norm_marketCoord_le u j) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
                _ = ‖backwardOperator (G_seq k) hsT i‖ *
                      ‖G.controlOp i j - (G_seq k).controlOp i j‖ * ‖u‖ := by ring
            exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
          have hsum_YB : ‖∑ j : Fin n, (iccIntegral hsT
              ⟨fun t ↦ backwardOperator G hsT i t (G.controlOp i j t (u j)), by fun_prop⟩ s T -
              iccIntegral hsT
              ⟨fun t ↦ backwardOperator (G_seq k) hsT i t ((G_seq k).controlOp i j t (u j)),
                by fun_prop⟩ s T)‖ ≤
              ∑ j : Fin n, (T - s) *
                ((‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖ *
                  ‖G.controlOp i j‖ +
                  ‖backwardOperator (G_seq k) hsT i‖ *
                    ‖G.controlOp i j - (G_seq k).controlOp i j‖) * ‖u‖) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hYB j)
          refine (norm_add_le _ _).trans ((add_le_add hsum_YB hF).trans_eq ?_)
          dsimp only [c]
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ = (∑ i : Fin n, c i k) * ‖u‖ := (Finset.sum_mul _ _ _).symm
  have hc_lim : Tendsto (fun k ↦ ∑ i : Fin n, c i k) atTop (𝓝 0) := by
    refine tendsto_fin_sum_zero c fun i ↦ ?_
    have hY_lim := tendsto_backwardOperator_of_tendstoPerturbedGame hsT hG i
    have hev_Y := eventually_norm_le_of_tendsto_sub (backwardOperator G hsT i)
      (fun k ↦ backwardOperator (G_seq k) hsT i) hY_lim
    have hj_lim : Tendsto (fun k ↦ ∑ j : Fin n,
        (‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖ * ‖G.controlOp i j‖ +
          ‖backwardOperator (G_seq k) hsT i‖ *
            ‖G.controlOp i j - (G_seq k).controlOp i j‖)) atTop (𝓝 0) := by
      refine tendsto_fin_sum_zero _ fun j ↦ ?_
      have h1 : Tendsto
          (fun k ↦ ‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖ *
            ‖G.controlOp i j‖) atTop (𝓝 0) := by
        simpa using hY_lim.mul_const ‖G.controlOp i j‖
      have h2 : Tendsto
          (fun k ↦ ‖backwardOperator (G_seq k) hsT i‖ *
            ‖G.controlOp i j - (G_seq k).controlOp i j‖) atTop (𝓝 0) :=
        tendsto_zero_mul_of_eventually_bounded (fun _ ↦ norm_nonneg _) hev_Y
          (fun _ ↦ norm_nonneg _) (hG.tendsto_controlOp i j)
      simpa using h1.add h2
    simpa [c] using (hj_lim.add (hG.tendsto_runningControlPayoff i)).const_mul (T - s)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hc_lim

/-- Norm convergence `‖Q - Q_k‖_{H^n} → 0` of the constant payoff vectors under
`TendstoPerturbedGame`. -/
theorem tendsto_gamePayoffConst_of_tendstoPerturbedGame {a b s T : ℝ} {n : ℕ}
    {G : DifferentialGame a b s T n} {G_seq : ℕ → DifferentialGame a b s T n}
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hsT : s ≤ T)
    (hG : TendstoPerturbedGame G G_seq ε₁ ε₂) :
    Tendsto (fun k ↦ ‖gamePayoffConst G hsT - gamePayoffConst (G_seq k) hsT‖) atTop (𝓝 0) := by
  have hcomp : CompactSpace (Icc s T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let sPt : Icc s T := ⟨s, left_mem_Icc.mpr hsT⟩
  let d : Fin n → ℕ → ℝ := fun i k ↦
    ‖G.basePayoff i - (G_seq k).basePayoff i‖ +
      (‖backwardOperator G hsT i‖ * ‖G.initDemand i - (G_seq k).initDemand i‖ +
        ‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖ *
          ‖(G_seq k).initDemand i‖) +
      (T - s) * (‖backwardOperator G hsT i‖ * ‖G.drift i - (G_seq k).drift i‖ +
        ‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖ * ‖(G_seq k).drift i‖)
  have hbound : ∀ k : ℕ,
      ‖gamePayoffConst G hsT - gamePayoffConst (G_seq k) hsT‖ ≤ ∑ i : Fin n, d i k := by
    intro k
    calc ‖gamePayoffConst G hsT - gamePayoffConst (G_seq k) hsT‖
        ≤ ∑ i : Fin n, ‖(gamePayoffConst G hsT - gamePayoffConst (G_seq k) hsT) i‖ :=
          norm_marketL2_le_sum_norm _
      _ ≤ ∑ i : Fin n, d i k := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [PiLp.sub_apply, gamePayoffConst_apply, gamePayoffConst_apply]
          let g₁ : C(Icc s T, SpatialL2 a b) :=
            ⟨fun t ↦ backwardOperator G hsT i t (G.drift i t), by fun_prop⟩
          let g₂ : C(Icc s T, SpatialL2 a b) :=
            ⟨fun t ↦ backwardOperator (G_seq k) hsT i t ((G_seq k).drift i t), by fun_prop⟩
          have hrew : (G.basePayoff i + backwardOperator G hsT i sPt (G.initDemand i) +
                iccIntegral hsT g₁ s T) -
              ((G_seq k).basePayoff i +
                backwardOperator (G_seq k) hsT i sPt ((G_seq k).initDemand i) +
                iccIntegral hsT g₂ s T) =
              (G.basePayoff i - (G_seq k).basePayoff i) +
              (backwardOperator G hsT i sPt (G.initDemand i - (G_seq k).initDemand i) +
                (backwardOperator G hsT i - backwardOperator (G_seq k) hsT i) sPt
                  ((G_seq k).initDemand i)) +
              iccIntegral hsT (g₁ - g₂) s T := by
            rw [iccIntegral_sub]
            simp only [ContinuousMap.sub_apply, sub_apply, map_sub]
            abel
          have hinit1 : ‖backwardOperator G hsT i sPt (G.initDemand i - (G_seq k).initDemand i)‖ ≤
              ‖backwardOperator G hsT i‖ * ‖G.initDemand i - (G_seq k).initDemand i‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right ((backwardOperator G hsT i).norm_coe_le_norm sPt)
                (norm_nonneg _))
          have hinit2 : ‖(backwardOperator G hsT i - backwardOperator (G_seq k) hsT i) sPt
              ((G_seq k).initDemand i)‖ ≤
              ‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖ *
                ‖(G_seq k).initDemand i‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right
                ((backwardOperator G hsT i - backwardOperator (G_seq k) hsT i).norm_coe_le_norm
                  sPt) (norm_nonneg _))
          have hdrift_int : ‖iccIntegral hsT (g₁ - g₂) s T‖ ≤
              (T - s) * (‖backwardOperator G hsT i‖ * ‖G.drift i - (G_seq k).drift i‖ +
                ‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖ *
                  ‖(G_seq k).drift i‖) := by
            refine norm_iccIntegral_le_of_subinterval hsT _ le_rfl hsT le_rfl fun t _ _ ↦ ?_
            have hsplit : (g₁ - g₂) t =
                backwardOperator G hsT i t ((G.drift i - (G_seq k).drift i) t) +
                (backwardOperator G hsT i - backwardOperator (G_seq k) hsT i) t
                  ((G_seq k).drift i t) := by
              simp only [g₁, g₂, ContinuousMap.sub_apply, ContinuousMap.coe_mk, sub_apply, map_sub]
              abel
            rw [hsplit]
            have hf1 : ‖backwardOperator G hsT i t ((G.drift i - (G_seq k).drift i) t)‖ ≤
                ‖backwardOperator G hsT i‖ * ‖G.drift i - (G_seq k).drift i‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul ((backwardOperator G hsT i).norm_coe_le_norm t)
                  ((G.drift i - (G_seq k).drift i).norm_coe_le_norm t) (norm_nonneg _)
                  (norm_nonneg _))
            have hf2 : ‖(backwardOperator G hsT i - backwardOperator (G_seq k) hsT i) t
                ((G_seq k).drift i t)‖ ≤
                ‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖ *
                  ‖(G_seq k).drift i‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul
                  ((backwardOperator G hsT i -
                    backwardOperator (G_seq k) hsT i).norm_coe_le_norm t)
                  (((G_seq k).drift i).norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))
            exact (norm_add_le _ _).trans (add_le_add hf1 hf2)
          change ‖(G.basePayoff i + backwardOperator G hsT i sPt (G.initDemand i) +
                iccIntegral hsT g₁ s T) -
              ((G_seq k).basePayoff i +
                backwardOperator (G_seq k) hsT i sPt ((G_seq k).initDemand i) +
                iccIntegral hsT g₂ s T)‖ ≤ d i k
          rw [hrew]
          exact (norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans
              (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add hinit1 hinit2))))
              hdrift_int)
  have hd_lim : Tendsto (fun k ↦ ∑ i : Fin n, d i k) atTop (𝓝 0) := by
    refine tendsto_fin_sum_zero d fun i ↦ ?_
    have hY_lim := tendsto_backwardOperator_of_tendstoPerturbedGame hsT hG i
    have hev_xi := eventually_norm_le_of_tendsto_sub (G.initDemand i)
      (fun k ↦ (G_seq k).initDemand i) (hG.tendsto_initDemand i)
    have hev_f := eventually_norm_le_of_tendsto_sub (G.drift i)
      (fun k ↦ (G_seq k).drift i) (hG.tendsto_drift i)
    have hxi1 : Tendsto
        (fun k ↦ ‖backwardOperator G hsT i‖ * ‖G.initDemand i - (G_seq k).initDemand i‖)
        atTop (𝓝 0) := by
      simpa using (hG.tendsto_initDemand i).const_mul ‖backwardOperator G hsT i‖
    have hxi2 : Tendsto
        (fun k ↦ ‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖ *
          ‖(G_seq k).initDemand i‖) atTop (𝓝 0) := by
      simpa [mul_comm] using tendsto_zero_mul_of_eventually_bounded (fun _ ↦ norm_nonneg _)
        hev_xi (fun _ ↦ norm_nonneg _) hY_lim
    have hf1 : Tendsto
        (fun k ↦ ‖backwardOperator G hsT i‖ * ‖G.drift i - (G_seq k).drift i‖)
        atTop (𝓝 0) := by
      simpa using (hG.tendsto_drift i).const_mul ‖backwardOperator G hsT i‖
    have hf2 : Tendsto
        (fun k ↦ ‖backwardOperator G hsT i - backwardOperator (G_seq k) hsT i‖ *
          ‖(G_seq k).drift i‖) atTop (𝓝 0) := by
      simpa [mul_comm] using tendsto_zero_mul_of_eventually_bounded (fun _ ↦ norm_nonneg _)
        hev_f (fun _ ↦ norm_nonneg _) hY_lim
    simpa [d] using ((hG.tendsto_basePayoff i).add (hxi1.add hxi2)).add
      ((hf1.add hf2).const_mul (T - s))
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hd_lim

/-- Universal operator-norm bound controlling the mixed game operator difference
`‖P^{\mathrm{MNE}} - P'^{\mathrm{MNE}}‖` by `2 * ‖P - P'‖`. -/
theorem norm_mneGameOperator_sub_le_two_mul {a b s T : ℝ} {n : ℕ}
    (G G' : DifferentialGame a b s T n) (hsT : s ≤ T) :
    ‖mneGameOperator G hsT - mneGameOperator G' hsT‖ ≤
      2 * ‖nneGameOperator G hsT - nneGameOperator G' hsT‖ := by
  let ΔP := nneGameOperator G hsT - nneGameOperator G' hsT
  have hdiag : ∀ i : Fin n,
      ‖(nneBlockEntry G hsT i i).adjoint - (nneBlockEntry G' hsT i i).adjoint‖ ≤ ‖ΔP‖ := by
    intro i
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ΔP) fun η ↦ ?_
    let w : MarketL2 a b n := WithLp.toLp 2 (Pi.single i η)
    have hcoord : (ΔP w) i = (nneBlockEntry G hsT i i - nneBlockEntry G' hsT i i) η := by
      simp only [ΔP, sub_apply, PiLp.sub_apply, nneGameOperator_apply_eq_sum]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · change nneBlockEntry G hsT i i ((Pi.single i η : Fin n → SpatialL2 a b) i) -
          nneBlockEntry G' hsT i i ((Pi.single i η : Fin n → SpatialL2 a b) i) = _
        rw [Pi.single_eq_same]
      · intro j _ hji
        change nneBlockEntry G hsT i j ((Pi.single i η : Fin n → SpatialL2 a b) j) -
          nneBlockEntry G' hsT i j ((Pi.single i η : Fin n → SpatialL2 a b) j) = 0
        rw [Pi.single_eq_of_ne hji, map_zero, map_zero, sub_self]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    calc ‖(nneBlockEntry G hsT i i - nneBlockEntry G' hsT i i) η‖
        = ‖(ΔP w) i‖ := by rw [hcoord]
      _ ≤ ‖ΔP w‖ := norm_marketCoord_le (ΔP w) i
      _ ≤ ‖ΔP‖ * ‖w‖ := ΔP.le_opNorm w
      _ ≤ ‖ΔP‖ * ‖η‖ :=
          mul_le_mul_of_nonneg_left (norm_marketSingle_le i η) (norm_nonneg ΔP)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  let adjVec : MarketL2 a b n := WithLp.toLp 2 fun i ↦
    ((nneBlockEntry G hsT i i).adjoint - (nneBlockEntry G' hsT i i).adjoint) (u i)
  have hdecomp : (mneGameOperator G hsT - mneGameOperator G' hsT) u = ΔP u + adjVec := by
    refine PiLp.ext fun i ↦ ?_
    simp only [ΔP, adjVec, sub_apply, PiLp.sub_apply, PiLp.add_apply,
      mneGameOperator_apply_eq_nneGameOperator_add]
    abel
  have hadj_norm : ‖adjVec‖ ≤ ‖ΔP‖ * ‖u‖ := by
    have hsq : ‖adjVec‖ ^ 2 ≤ (‖ΔP‖ * ‖u‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : ‖adjVec i‖ ≤ ‖ΔP‖ * ‖u i‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hdiag i) (norm_nonneg (u i)))
      exact (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans_eq (mul_pow _ _ 2)
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg ΔP) (norm_nonneg u))).2
  calc ‖(mneGameOperator G hsT - mneGameOperator G' hsT) u‖
      = ‖ΔP u + adjVec‖ := congrArg norm hdecomp
    _ ≤ ‖ΔP u‖ + ‖adjVec‖ := norm_add_le _ _
    _ ≤ ‖ΔP‖ * ‖u‖ + ‖ΔP‖ * ‖u‖ := add_le_add (ΔP.le_opNorm u) hadj_norm
    _ = (2 * ‖ΔP‖) * ‖u‖ := by ring

/-- Operator-norm convergence `‖P^{\mathrm{MNE}} - P_k^{\mathrm{MNE}}‖_{L(H^n)} → 0` of the mixed
game operators under `TendstoPerturbedGame`. -/
theorem tendsto_mneGameOperator_of_tendstoPerturbedGame {a b s T : ℝ} {n : ℕ}
    {G : DifferentialGame a b s T n} {G_seq : ℕ → DifferentialGame a b s T n}
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hsT : s ≤ T)
    (hG : TendstoPerturbedGame G G_seq ε₁ ε₂) :
    Tendsto (fun k ↦ ‖mneGameOperator G hsT - mneGameOperator (G_seq k) hsT‖) atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun k ↦ 2 * ‖nneGameOperator G hsT - nneGameOperator (G_seq k) hsT‖) atTop (𝓝 0) := by
    simpa using (tendsto_nneGameOperator_of_tendstoPerturbedGame hsT hG).const_mul 2
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_mneGameOperator_sub_le_two_mul G (G_seq k) hsT) hlim

/-- Eventual coercivity with modulus `ε_P / 4` along any operator sequence `P_seq` converging in
operator norm to an `ε_P`-coercive operator `P` (`0 < ε_P`). -/
theorem eventually_isCoerciveOperator_of_tendsto {a b : ℝ} {n : ℕ} {ε_P : ℝ} (hεP : 0 < ε_P)
    {P : MarketL2 a b n →L[ℝ] MarketL2 a b n} (hP : IsCoerciveOperator ε_P P)
    {P_seq : ℕ → MarketL2 a b n →L[ℝ] MarketL2 a b n}
    (hlim : Tendsto (fun k ↦ ‖P - P_seq k‖) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, IsCoerciveOperator (ε_P / 4) (P_seq k) := by
  filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < 3 * ε_P / 4))] with k hk
  rw [isCoerciveOperator_iff]
  intro Z
  have hdiff : ⟪(P - P_seq k) Z, Z⟫ ≤ (3 * ε_P / 4) * ‖Z‖ ^ 2 := by
    calc ⟪(P - P_seq k) Z, Z⟫
        ≤ ‖(P - P_seq k) Z‖ * ‖Z‖ := real_inner_le_norm _ _
      _ ≤ (‖P - P_seq k‖ * ‖Z‖) * ‖Z‖ :=
          mul_le_mul_of_nonneg_right ((P - P_seq k).le_opNorm Z) (norm_nonneg Z)
      _ ≤ ((3 * ε_P / 4) * ‖Z‖) * ‖Z‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hk.le (norm_nonneg Z)) (norm_nonneg Z)
      _ = (3 * ε_P / 4) * ‖Z‖ ^ 2 := by ring
  have hP_Z : ε_P * ‖Z‖ ^ 2 ≤ ⟪P Z, Z⟫ := isCoerciveOperator_iff.mp hP Z
  rw [sub_apply, inner_sub_left] at hdiff
  linarith

/-- Eventual `(ε_P / 4)`-coercivity of `nneGameOperator (G_seq k) hsT` when `nneGameOperator G hsT`
is `ε_P`-coercive (`0 < ε_P`) and `TendstoPerturbedGame G G_seq ε₁ ε₂` holds. -/
theorem eventually_isCoerciveOperator_perturbed {a b s T : ℝ} {n : ℕ}
    {G : DifferentialGame a b s T n} {G_seq : ℕ → DifferentialGame a b s T n}
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hsT : s ≤ T)
    {ε_P : ℝ} (hεP : 0 < ε_P) (hP : IsCoerciveOperator ε_P (nneGameOperator G hsT))
    (hG : TendstoPerturbedGame G G_seq ε₁ ε₂) :
    ∀ᶠ k in atTop, IsCoerciveOperator (ε_P / 4) (nneGameOperator (G_seq k) hsT) :=
  eventually_isCoerciveOperator_of_tendsto hεP hP
    (tendsto_nneGameOperator_of_tendstoPerturbedGame hsT hG)

/-- Existence of a positive integer threshold `N₀` above which every perturbed operator
`nneGameOperator (G_seq k) hsT` (`k > N₀`) is `(ε_P / 4)`-coercive. -/
theorem exists_nat_isCoerciveOperator_perturbed {a b s T : ℝ} {n : ℕ}
    {G : DifferentialGame a b s T n} {G_seq : ℕ → DifferentialGame a b s T n}
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hsT : s ≤ T)
    {ε_P : ℝ} (hεP : 0 < ε_P) (hP : IsCoerciveOperator ε_P (nneGameOperator G hsT))
    (hG : TendstoPerturbedGame G G_seq ε₁ ε₂) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ k > N₀, IsCoerciveOperator (ε_P / 4) (nneGameOperator (G_seq k) hsT) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_isCoerciveOperator_perturbed hsT hεP hP hG)
  exact ⟨N + 1, Nat.succ_pos N, fun k hk ↦ hN k (by omega)⟩

/-- Eventual negative definiteness with modulus `ε_P / 4` along any operator sequence `P_seq`
converging in operator norm to an `ε_P`-negative-definite operator `P` (`0 < ε_P`). -/
theorem eventually_isNegativeDefiniteOperator_of_tendsto {a b : ℝ} {n : ℕ} {ε_P : ℝ}
    (hεP : 0 < ε_P) {P : MarketL2 a b n →L[ℝ] MarketL2 a b n}
    (hP : IsNegativeDefiniteOperator ε_P P)
    {P_seq : ℕ → MarketL2 a b n →L[ℝ] MarketL2 a b n}
    (hlim : Tendsto (fun k ↦ ‖P - P_seq k‖) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, IsNegativeDefiniteOperator (ε_P / 4) (P_seq k) := by
  simp_rw [isNegativeDefiniteOperator_iff_isCoerciveOperator_neg] at hP ⊢
  have hlim_neg : Tendsto (fun k ↦ ‖(-P) - (-P_seq k)‖) atTop (𝓝 0) := by
    have heq : (fun k ↦ ‖(-P) - (-P_seq k)‖) = fun k ↦ ‖P - P_seq k‖ := by
      ext k
      rw [← neg_sub', norm_neg]
    rwa [heq]
  exact eventually_isCoerciveOperator_of_tendsto hεP hP hlim_neg

/-- Existence of a positive integer threshold `N₀` above which every perturbed mixed game operator
`mneGameOperator (G_seq k) hsT` (`k > N₀`) is `(ε_P / 4)`-negative-definite. -/
theorem exists_nat_isNegativeDefiniteOperator_perturbed {a b s T : ℝ} {n : ℕ}
    {G : DifferentialGame a b s T n} {G_seq : ℕ → DifferentialGame a b s T n}
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hsT : s ≤ T)
    {ε_P : ℝ} (hεP : 0 < ε_P) (hP : IsNegativeDefiniteOperator ε_P (mneGameOperator G hsT))
    (hG : TendstoPerturbedGame G G_seq ε₁ ε₂) :
    ∃ N₀ : ℕ, 0 < N₀ ∧
      ∀ k > N₀, IsNegativeDefiniteOperator (ε_P / 4) (mneGameOperator (G_seq k) hsT) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_isNegativeDefiniteOperator_of_tendsto hεP hP
      (tendsto_mneGameOperator_of_tendstoPerturbedGame hsT hG))
  exact ⟨N + 1, Nat.succ_pos N, fun k hk ↦ hN k (by omega)⟩

end Papers.arxiv_2508_07623
