module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxin Zhou, Stefano Cipolla, Phan Tu
   Vuong, "Anderson Accelerated Primal-Dual Hybrid Gradient for solving LP", arXiv:2508.08062,
   https://arxiv.org/abs/2508.08062. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PolyhedralProximal
public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.FirstOrder.WeightedQuasiFejer
public import Papers.arxiv_2508_08062.Defs

/-!
# Preliminaries, LP Duality, and Dual Bound-Cone Characterization

Formalization of the variational preliminaries, LP duality derivation, and dual bound-cone
characterization from Section 2, Remark 1 (`INFORMS-IJOC-Template.tex:383–386`), and
Supplementary Material Section 0.1 (`INFORMS-IJOC-Template.tex:1325–1491`) of Zhou–Cipolla–Vuong,
*"Anderson Accelerated Primal-Dual Hybrid Gradient for solving LP"* (`arXiv:2508.08062`, dated
2026-07-10):

1. **Variational and metric preliminaries**: Hilbert projection distance and non-expansiveness,
   orthant normal-cone orthogonality, unit-step proximal–subgradient equivalence, indicator
   Fenchel conjugate formula, and finite-dimensional weighted quasi-Fejér cluster-point
   convergence.
2. **LP duality and KKT optimality**: Lagrangian reduction to dual objective, exact duality gap
   identity, weak duality, zero duality gap and primal/dual optimality at KKT solutions.
3. **Dual bound-cone characterization**: coordinatewise normal cone of
   extended intervals, subdifferential inclusion `-(λ⁺ - λ⁻) ∈ ∂ I_X(x)` at KKT solutions, and
   exact identity `Λ = ⋃ x ∈ X, -∂ I_X(x)`.
4. **Intended-domain non-vacuity witness**: an explicit `LPBoxProblem 1 1 2` certified by an
   explicit primal–dual KKT witness.

## Main declarations

- **Preliminary bridges**:
  `norm_sub_hilbertProjection_eq_infDist`, `norm_hilbertProjection_sub_le`,
  `inner_eq_zero_of_mem_convexNormalCone_nonnegOrthant`,
  `eq_proximalOp_one_iff_mem_subdifferential`, `fenchelConjugate_indicatorEReal_eq`,
  `fenchelConjugate_indicatorEReal_le_coe_iff`, `fenchelConjugate_indicatorEReal_ne_top_iff`,
  `exists_mem_and_tendsto_iff_cluster_of_quasiFejer`.
- **LP duality and bound-cone characterization**:
  `LPBoxProblem.lagrangian_eq_dotProduct_add_dualObj`,
  `LPBoxProblem.lagrangian_eq_dualObj_of_stationary`, `LPBoxProblem.dualityGap_eq`,
  `LPBoxProblem.weakDuality`, `LPBoxProblem.IsKKTSolution.dualityGap_eq_zero`,
  `LPBoxProblem.IsKKTSolution.primalOptimal`, `LPBoxProblem.IsKKTSolution.dualOptimal`,
  `LPBoxProblem.mem_subdifferential_indicatorEReal_primalBox_iff`,
  `LPBoxProblem.IsKKTSolution.neg_lam_mem_subdifferential_indicator_primalBox`,
  `LPBoxProblem.mem_dualBoundCone_of_neg_mem_subdifferential_indicator_primalBox`,
  `LPBoxProblem.dualBoundCone_eq_union_neg_subdifferential`,
  `LPBoxProblem.mem_dualBoundCone_iff_exists_neg_mem_subdifferential`.
- **Non-vacuity witness**:
  `witnessLPProblem`, `witnessPrimalX`, `witnessDualY`, `witnessLamPlus`, `witnessLamMinus`,
  `witnessLPProblem_isBoxWellPosed`, `witnessLPProblem_isKKTSolution`,
  `witnessLPProblem_primalOptimal`, `witnessLPProblem_dualOptimal`,
  `witnessLPProblem_dualityGap_eq_zero`, `witnessLPProblem_neg_lam_mem_subdifferential`.

## Source correspondence

Anchored to `INFORMS-IJOC-Template.tex` (`arXiv:2508.08062`, dated
2026-07-10):
- Section 2 (`INFORMS-IJOC-Template.tex:169–239`): Definition 1, Definition 3, Lemma 1,
  Definition 4, Definition 5, Lemma 2.
- Section 2.1 (`INFORMS-IJOC-Template.tex:241–309`), Remark 1
  (`INFORMS-IJOC-Template.tex:383–386`), and Supplementary Material Section 0.1
  (`INFORMS-IJOC-Template.tex:1325–1491`).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2508_08062

/-! ### 1. Variational and Metric Preliminaries -/

section Preliminaries

/-- The Hilbert metric projection onto a nonempty complete convex set `K` realizes the Euclidean
distance `Metric.infDist z K`. -/
theorem norm_sub_hilbertProjection_eq_infDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (z : E) :
    ‖z - GameTheory.hilbertProjection K hne hcomp hconv z‖ = Metric.infDist z K := by
  refine le_antisymm ?_ ?_
  · rw [GameTheory.norm_sub_hilbertProjection_eq_iInf]
    refine (Metric.le_infDist hne).mpr fun w hw ↦ ?_
    exact (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ ⟨w, hw⟩).trans_eq
      (dist_eq_norm z w).symm
  · simpa only [dist_eq_norm] using
      Metric.infDist_le_dist_of_mem (GameTheory.hilbertProjection_mem K hne hcomp hconv z)

/-- Non-expansiveness (`1`-Lipschitz property) of `GameTheory.hilbertProjection` in Euclidean norm
form. -/
theorem norm_hilbertProjection_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x y : E) :
    ‖GameTheory.hilbertProjection K hne hcomp hconv x -
        GameTheory.hilbertProjection K hne hcomp hconv y‖ ≤ ‖x - y‖ := by
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    (GameTheory.lipschitzWith_one_hilbertProjection K hne hcomp hconv).dist_le_mul x y

/-- Orthogonality of normal-cone vectors on the nonnegative orthant: if `x ∈ ℝⁿ₊` and
`v ∈ N_{ℝⁿ₊}(x)`, then `⟪v, x⟫_ℝ = 0`. -/
theorem inner_eq_zero_of_mem_convexNormalCone_nonnegOrthant {n : Type*} [Fintype n]
    {x v : EuclideanSpace ℝ n}
    (hx : x ∈ (ProperCone.nonnegOrthant n : Set (EuclideanSpace ℝ n)))
    (hv : v ∈ VariationalAnalysis.convexNormalCone
      (ProperCone.nonnegOrthant n : Set (EuclideanSpace ℝ n)) x) :
    ⟪v, x⟫_ℝ = 0 := by
  have h0_mem : (0 : EuclideanSpace ℝ n) ∈
      (ProperCone.nonnegOrthant n : Set (EuclideanSpace ℝ n)) :=
    ProperCone.mem_nonnegOrthant_iff.mpr fun _ ↦ le_rfl
  have h2_mem : (2 : ℝ) • x ∈
      (ProperCone.nonnegOrthant n : Set (EuclideanSpace ℝ n)) :=
    ProperCone.mem_nonnegOrthant_iff.mpr fun i ↦
      mul_nonneg (by norm_num) (ProperCone.mem_nonnegOrthant_iff.mp hx i)
  have hle0 := (VariationalAnalysis.mem_convexNormalCone_iff.mp hv).2 0 h0_mem
  have hle2 := (VariationalAnalysis.mem_convexNormalCone_iff.mp hv).2 ((2 : ℝ) • x) h2_mem
  rw [zero_sub, inner_neg_right, neg_nonpos] at hle0
  rw [show (2 : ℝ) • x - x = x by rw [two_smul, add_sub_cancel_right]] at hle2
  linarith

/-- Unit-step proximal–subgradient equivalence for `φ ∈ Γ₀(H)`:
`u = prox_φ(x) ↔ x - u ∈ ∂φ(u)`. -/
theorem eq_proximalOp_one_iff_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.InGamma0 φ)
    {x u : H} :
    u = VariationalAnalysis.proximalOp φ 1 x ↔
      x - u ∈ TauCeti.subdifferential (innerₗ H) φ u := by
  have hprop : VariationalAnalysis.IsProperPotential φ :=
    ⟨hφ.isProper.ne_bot, hφ.isProper.exists_ne_top⟩
  simpa only [NNReal.coe_one, inv_one, one_smul] using
    VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hprop hφ.convex_epigraph
      hφ.lowerSemicontinuous zero_lt_one

/-- Conjugate of an indicator function: `(I_C)⋆(y) = ⨆ x ∈ C, ⟪y, x⟫_ℝ` in `EReal`. -/
theorem fenchelConjugate_indicatorEReal_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : Set E) (y : E) :
    TauCeti.fenchelConjugate (innerₗ E) (MonotoneOperator.indicatorEReal C) y =
      ⨆ x ∈ C, (⟪y, x⟫_ℝ : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
  · rw [innerₗ_apply_apply]
    by_cases hx : x ∈ C
    · rw [MonotoneOperator.indicatorEReal_of_mem hx, sub_zero, real_inner_comm]
      exact le_biSup (fun z ↦ (⟪y, z⟫_ℝ : EReal)) hx
    · rw [MonotoneOperator.indicatorEReal_of_notMem hx, EReal.sub_top]
      exact bot_le
  · refine le_iSup_of_le x ?_
    rw [innerₗ_apply_apply, MonotoneOperator.indicatorEReal_of_mem hx, sub_zero, real_inner_comm]

/-- Upper-bound characterization of the indicator conjugate:
`(I_C)⋆(y) ≤ r ↔ ∀ x ∈ C, ⟪y, x⟫_ℝ ≤ r`. -/
theorem fenchelConjugate_indicatorEReal_le_coe_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {y : E} {r : ℝ} :
    TauCeti.fenchelConjugate (innerₗ E) (MonotoneOperator.indicatorEReal C) y ≤ (r : EReal) ↔
      ∀ x ∈ C, ⟪y, x⟫_ℝ ≤ r := by
  rw [fenchelConjugate_indicatorEReal_eq]
  simp only [iSup₂_le_iff, EReal.coe_le_coe_iff]

/-- Finiteness characterization of the indicator conjugate:
`(I_C)⋆(y) ≠ ⊤ ↔ ∃ r : ℝ, ∀ x ∈ C, ⟪y, x⟫_ℝ ≤ r`. -/
theorem fenchelConjugate_indicatorEReal_ne_top_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {y : E} :
    TauCeti.fenchelConjugate (innerₗ E) (MonotoneOperator.indicatorEReal C) y ≠ ⊤ ↔
      ∃ r : ℝ, ∀ x ∈ C, ⟪y, x⟫_ℝ ≤ r := by
  constructor
  · intro hne
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ E)
        (MonotoneOperator.indicatorEReal C) y) ⊥ with hbot | hbot
    · refine ⟨0, fun x hx ↦ ?_⟩
      have hle : TauCeti.fenchelConjugate (innerₗ E)
          (MonotoneOperator.indicatorEReal C) y ≤ (0 : EReal) := hbot ▸ bot_le
      exact (fenchelConjugate_indicatorEReal_le_coe_iff.mp hle) x hx
    · set r := (TauCeti.fenchelConjugate (innerₗ E) (MonotoneOperator.indicatorEReal C) y).toReal
      have hcoe : (r : EReal) = TauCeti.fenchelConjugate (innerₗ E)
          (MonotoneOperator.indicatorEReal C) y := EReal.coe_toReal hne hbot
      exact ⟨r, fenchelConjugate_indicatorEReal_le_coe_iff.mp hcoe.ge⟩
  · rintro ⟨r, hr⟩
    exact ne_top_of_le_ne_top (EReal.coe_ne_top r)
      (fenchelConjugate_indicatorEReal_le_coe_iff.mpr hr)

/-- Finite-dimensional cluster-point convergence characterization for $M$-metric quasi-Fejér
monotone sequences: `u` converges to a point in nonempty `C` iff every subsequential cluster point
of `u` lies in `C`. -/
theorem exists_mem_and_tendsto_iff_cluster_of_quasiFejer {d : ℕ}
    {M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {lMin lMax : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {u : ℕ → EuclideanSpace ℝ (Fin d)}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hC : C.Nonempty)
    (hu : Optimization.IsMetricQuasiFejerMonotone M C u) :
    (∃ z ∈ C, Tendsto u atTop (𝓝 z)) ↔
      ∀ (φ : ℕ → ℕ) (z : EuclideanSpace ℝ (Fin d)),
        StrictMono φ → Tendsto (u ∘ φ) atTop (𝓝 z) → z ∈ C := by
  rw [hu.exists_mem_and_tendsto_iff_forall_cluster hM hC]
  exact ⟨fun h φ z hφ hlim ↦ h z ⟨φ, hφ, hlim⟩, fun h z ⟨φ, hφ, hlim⟩ ↦ h φ z hφ hlim⟩

end Preliminaries

namespace LPBoxProblem

/-! ### 2. Lagrangian Reduction and Weak Duality -/

section Duality

variable {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n)

/-- Exact Lagrangian rearrangement isolating the dual stationarity residual and `P.dualObj`. -/
theorem lagrangian_eq_dotProduct_add_dualObj (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (lamPlus lamMinus : Fin n → ℝ) :
    P.lagrangian x y lamPlus lamMinus =
      (P.c - P.Kᵀ *ᵥ y.ofLp + lamMinus - lamPlus) ⬝ᵥ x.ofLp +
        P.dualObj y lamPlus lamMinus := by
  have hG : (fun i ↦ y (.inl i)) ⬝ᵥ (P.G *ᵥ x.ofLp) =
      (P.Gᵀ *ᵥ (fun i ↦ y (.inl i))) ⬝ᵥ x.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hA : (fun i ↦ y (.inr i)) ⬝ᵥ (P.A *ᵥ x.ofLp) =
      (P.Aᵀ *ᵥ (fun i ↦ y (.inr i))) ⬝ᵥ x.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hq : P.q ⬝ᵥ y.ofLp =
      (fun i ↦ y (.inl i)) ⬝ᵥ P.h + (fun i ↦ y (.inr i)) ⬝ᵥ P.b := by
    rw [P.q_dotProduct, dotProduct_comm (fun i ↦ y (.inl i)),
      dotProduct_comm (fun i ↦ y (.inr i))]
  rw [lagrangian_def, dualObj_def, hq, P.K_transpose_mulVec y.ofLp]
  simp only [dotProduct_sub, sub_dotProduct, add_dotProduct, hG, hA]
  ring

/-- When dual stationarity holds, `P.lagrangian` reduces to `P.dualObj`. -/
theorem lagrangian_eq_dualObj_of_stationary (x : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lamPlus lamMinus : Fin n → ℝ}
    (hstat : P.dualStationary y lamPlus lamMinus) :
    P.lagrangian x y lamPlus lamMinus = P.dualObj y lamPlus lamMinus := by
  rw [P.lagrangian_eq_dotProduct_add_dualObj x y lamPlus lamMinus, P.dualStationary_def] at *
  rw [hstat, zero_dotProduct, zero_add]

/-- Exact primal–dual objective gap identity when `P.A *ᵥ x.ofLp = P.b` and dual stationarity
holds. -/
theorem dualityGap_eq {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lamPlus lamMinus : Fin n → ℝ}
    (hA : P.A *ᵥ x.ofLp = P.b) (hstat : P.dualStationary y lamPlus lamMinus) :
    P.c ⬝ᵥ x.ofLp - P.dualObj y lamPlus lamMinus =
      (∑ i : Fin m₁, y (.inl i) * ((P.G *ᵥ x.ofLp) i - P.h i)) +
        (∑ i : Fin n, lamPlus i * (x i - (P.l i).toReal)) +
        (∑ i : Fin n, lamMinus i * ((P.u i).toReal - x i)) := by
  have hlag := P.lagrangian_eq_dualObj_of_stationary x hstat
  rw [← hlag, lagrangian_def, hA, sub_self, dotProduct_zero, add_zero, effLowerPairing_eq_sum,
    effUpperPairing_eq_sum]
  have hGsum : (fun i ↦ y (.inl i)) ⬝ᵥ (P.h - P.G *ᵥ x.ofLp) =
      -(∑ i : Fin m₁, y (.inl i) * ((P.G *ᵥ x.ofLp) i - P.h i)) := by
    simp only [dotProduct, Pi.sub_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hl_sum : (∑ i : Fin n, (P.l i).toReal * lamPlus i) - lamPlus ⬝ᵥ x.ofLp =
      -(∑ i : Fin n, lamPlus i * (x i - (P.l i).toReal)) := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hu_sum : lamMinus ⬝ᵥ x.ofLp - (∑ i : Fin n, (P.u i).toReal * lamMinus i) =
      -(∑ i : Fin n, lamMinus i * ((P.u i).toReal - x i)) := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma toReal_le_of_mem_extendedScalarInterval {a b : EReal} {t : ℝ}
    (ht : t ∈ BoxProjection.extendedScalarInterval a b) (ha : a ≠ ⊥) : a.toReal ≤ t := by
  have htop : a ≠ ⊤ := fun h ↦ EReal.coe_ne_top t (top_le_iff.mp (h ▸ ht.1))
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop ha]
  exact ht.1

private lemma le_toReal_of_mem_extendedScalarInterval {a b : EReal} {t : ℝ}
    (ht : t ∈ BoxProjection.extendedScalarInterval a b) (hb : b ≠ ⊤) : t ≤ b.toReal := by
  have hbot : b ≠ ⊥ := fun h ↦ EReal.coe_ne_bot t (le_bot_iff.mp (h ▸ ht.2))
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hb hbot]
  exact ht.2

/-- **Weak duality** for a box-constrained LP: for any primal feasible `x` and dual feasible
`(y, lamPlus, lamMinus)`, `P.dualObj y lamPlus lamMinus ≤ P.c ⬝ᵥ x.ofLp`. -/
theorem weakDuality {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lamPlus lamMinus : Fin n → ℝ}
    (hx : P.IsPrimalFeasible x) (hy : P.IsDualFeasible y lamPlus lamMinus) :
    P.dualObj y lamPlus lamMinus ≤ P.c ⬝ᵥ x.ofLp := by
  have hgap := P.dualityGap_eq hx.A_mulVec_eq hy.dualStationary
  have h1 : 0 ≤ ∑ i : Fin m₁, y (.inl i) * ((P.G *ᵥ x.ofLp) i - P.h i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (P.mem_dualCone_iff.mp hy.mem_dualCone i) (sub_nonneg.mpr (hx.ge_h i))
  have h2 : 0 ≤ ∑ i : Fin n, lamPlus i * (x i - (P.l i).toReal) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hl : P.l i = ⊥
    · rw [hy.lamPlus_eq_zero_of_eq_bot hl, zero_mul]
    · exact mul_nonneg (hy.lamPlus_nonneg i)
        (sub_nonneg.mpr (toReal_le_of_mem_extendedScalarInterval
          (P.mem_primalBox_iff.mp hx.mem_primalBox i) hl))
  have h3 : 0 ≤ ∑ i : Fin n, lamMinus i * ((P.u i).toReal - x i) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hu : P.u i = ⊤
    · rw [hy.lamMinus_eq_zero_of_eq_top hu, zero_mul]
    · exact mul_nonneg (hy.lamMinus_nonneg i)
        (sub_nonneg.mpr (le_toReal_of_mem_extendedScalarInterval
          (P.mem_primalBox_iff.mp hx.mem_primalBox i) hu))
  linarith

end Duality

/-! ### 3. KKT Optimality and Dual Bound-Cone Characterization -/

section KKTAndLambda

variable {m₁ m₂ n : ℕ}

/-- Strong (zero-gap) duality at a KKT solution: `P.c ⬝ᵥ x.ofLp = P.dualObj y lamPlus lamMinus`.
-/
theorem IsKKTSolution.dualityGap_eq_zero {P : LPBoxProblem m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lamPlus lamMinus : Fin n → ℝ} (h : P.IsKKTSolution x y lamPlus lamMinus) :
    P.c ⬝ᵥ x.ofLp = P.dualObj y lamPlus lamMinus := by
  have hgap := P.dualityGap_eq h.isPrimalFeasible.A_mulVec_eq h.isDualFeasible.dualStationary
  have h1 : ∑ i : Fin m₁, y (.inl i) * ((P.G *ᵥ x.ofLp) i - P.h i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ h.compSlack_ineq i
  have h2 : ∑ i : Fin n, lamPlus i * (x i - (P.l i).toReal) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hl : P.l i = ⊥
    · rw [h.isDualFeasible.lamPlus_eq_zero_of_eq_bot hl, zero_mul]
    · exact h.compSlack_lower hl
  have h3 : ∑ i : Fin n, lamMinus i * ((P.u i).toReal - x i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hu : P.u i = ⊤
    · rw [h.isDualFeasible.lamMinus_eq_zero_of_eq_top hu, zero_mul]
    · exact h.compSlack_upper hu
  linarith

/-- Every KKT solution is primal optimal for `P`. -/
theorem IsKKTSolution.primalOptimal {P : LPBoxProblem m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lamPlus lamMinus : Fin n → ℝ} (h : P.IsKKTSolution x y lamPlus lamMinus) :
    P.IsPrimalOptimal x :=
  P.isPrimalOptimal_iff.mpr ⟨h.isPrimalFeasible, fun _ hx' ↦
    h.dualityGap_eq_zero.trans_le (P.weakDuality hx' h.isDualFeasible)⟩

/-- Every KKT solution is dual optimal for `P`. -/
theorem IsKKTSolution.dualOptimal {P : LPBoxProblem m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lamPlus lamMinus : Fin n → ℝ} (h : P.IsKKTSolution x y lamPlus lamMinus) :
    P.IsDualOptimal y lamPlus lamMinus :=
  P.isDualOptimal_iff.mpr ⟨h.isDualFeasible, fun _ _ _ hy' ↦
    (P.weakDuality h.isPrimalFeasible hy').trans_eq h.dualityGap_eq_zero⟩

/-- Product decomposition of the indicator subdifferential `∂ I_X(x)` of `P.primalBox` into
coordinatewise normal cones `N_{Xᵢ}(xᵢ)`. -/
theorem mem_subdifferential_indicatorEReal_primalBox_iff (P : LPBoxProblem m₁ m₂ n)
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (MonotoneOperator.indicatorEReal P.primalBox) x ↔
      x ∈ P.primalBox ∧ ∀ i : Fin n,
        v i ∈ VariationalAnalysis.convexNormalCone
          (BoxProjection.extendedScalarInterval (P.l i) (P.u i)) (x i) := by
  classical
  rw [MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone,
    VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [VariationalAnalysis.mem_convexNormalCone_iff, mem_primalBox_iff,
    PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i ↦ ⟨hx i, fun s hs ↦ ?_⟩⟩
    let z : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun j ↦ if j = i then s else x j
    have hz : ∀ j, z j ∈ BoxProjection.extendedScalarInterval (P.l j) (P.u j) := fun j ↦ by
      dsimp only [z]
      by_cases hj : j = i
      · subst hj; simpa
      · simpa [hj] using hx j
    have hineq := h z hz
    rw [Finset.sum_eq_single i] at hineq
    · simpa [z] using hineq
    · intro j _ hj
      simp [z, hj]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun z hz ↦ Finset.sum_nonpos fun i _ ↦ ?_⟩
    exact (h i).2 (z i) (hz i)

/-- Normal cone of the compact scalar interval `[r, s]` (`r ≤ s`) at `t ∈ [r, s]`:
`{0}` in the interior `r < t < s`, `Iic 0` at `t = r < s`, `Ici 0` at `r < t = s`, and `univ`
when `t = r = s`. -/
theorem mem_convexNormalCone_extendedScalarInterval_coe_coe {r s t v : ℝ} (hrs : r ≤ s)
    (ht : t ∈ BoxProjection.extendedScalarInterval (r : EReal) (s : EReal)) :
    v ∈ VariationalAnalysis.convexNormalCone
        (BoxProjection.extendedScalarInterval (r : EReal) (s : EReal)) t ↔
      (r < t ∧ t < s → v = 0) ∧ (t = r ∧ r < s → v ≤ 0) ∧ (r < t ∧ t = s → 0 ≤ v) := by
  rw [BoxProjection.extendedScalarInterval_coe_coe_eq_Icc] at ht ⊢
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [ht, true_and, RCLike.inner_apply, conj_trivial]
  constructor
  · intro hv
    refine ⟨fun ⟨hrt, hts⟩ ↦ ?_, fun ⟨htr, hrs_lt⟩ ↦ ?_, fun ⟨hrt, hts⟩ ↦ ?_⟩
    · have h1 := hv r ⟨le_rfl, hrs⟩
      have h2 := hv s ⟨hrs, le_rfl⟩
      have hv1 : 0 ≤ v := by
        by_contra hn
        have hpos : 0 < (r - t) * v := mul_pos_of_neg_of_neg (sub_neg.mpr hrt) (lt_of_not_ge hn)
        linarith
      have hv2 : v ≤ 0 := by
        by_contra hn
        have hpos : 0 < (s - t) * v := mul_pos (sub_pos.mpr hts) (lt_of_not_ge hn)
        linarith
      linarith
    · have h2 := hv s ⟨hrs, le_rfl⟩
      rw [htr] at h2
      by_contra hn
      have hpos : 0 < (s - r) * v := mul_pos (sub_pos.mpr hrs_lt) (lt_of_not_ge hn)
      linarith
    · have h1 := hv r ⟨le_rfl, hrs⟩
      rw [hts] at h1
      by_contra hn
      have hpos : 0 < (r - s) * v :=
        mul_pos_of_neg_of_neg (sub_neg.mpr (hrt.trans_eq hts)) (lt_of_not_ge hn)
      linarith
  · rintro ⟨h_int, h_lo, h_hi⟩ y ⟨hry, hys⟩
    rcases eq_or_lt_of_le ht.1 with rfl | hrt
    · rcases eq_or_lt_of_le hrs with rfl | hrs_lt
      · have hyr : y = r := le_antisymm hys hry
        simp [hyr]
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hry) (h_lo ⟨rfl, hrs_lt⟩)
    · rcases eq_or_lt_of_le ht.2 with rfl | hts
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hys) (h_hi ⟨hrt, rfl⟩)
      · rw [h_int ⟨hrt, hts⟩, mul_zero]

/-- Normal cone of `(-∞, +∞)` at `t` is `{0}`. -/
theorem mem_convexNormalCone_extendedScalarInterval_bot_top {t v : ℝ} :
    v ∈ VariationalAnalysis.convexNormalCone (BoxProjection.extendedScalarInterval ⊥ ⊤) t ↔
      v = 0 := by
  rw [BoxProjection.extendedScalarInterval_bot_top_eq_univ,
    VariationalAnalysis.convexNormalCone_univ, Set.mem_singleton_iff]

/-- Normal cone of `(-∞, s]` at `t ≤ s`: `{0}` when `t < s` and `Ici 0` when `t = s`. -/
theorem mem_convexNormalCone_extendedScalarInterval_bot_coe {s t v : ℝ}
    (ht : t ∈ BoxProjection.extendedScalarInterval ⊥ (s : EReal)) :
    v ∈ VariationalAnalysis.convexNormalCone
        (BoxProjection.extendedScalarInterval ⊥ (s : EReal)) t ↔
      (t < s → v = 0) ∧ (t = s → 0 ≤ v) := by
  rw [BoxProjection.extendedScalarInterval_bot_coe_eq_Iic] at ht ⊢
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [ht, true_and, Set.mem_Iic, RCLike.inner_apply, conj_trivial]
  constructor
  · intro hv
    refine ⟨fun hts ↦ ?_, fun hts ↦ ?_⟩
    · have h1 := hv s le_rfl
      have h2 := hv (t - 1) (by linarith [show t ≤ s from ht])
      ring_nf at h2
      have hv_nonpos : v ≤ 0 := by
        by_contra hn
        have hpos : 0 < (s - t) * v := mul_pos (sub_pos.mpr hts) (lt_of_not_ge hn)
        linarith
      linarith
    · have h2 := hv (s - 1) (by linarith)
      rw [hts] at h2
      ring_nf at h2
      linarith
  · rintro ⟨h_lt, h_eq⟩ y hy
    rcases eq_or_lt_of_le (show t ≤ s from ht) with rfl | hts
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (h_eq rfl)
    · rw [h_lt hts, mul_zero]

/-- Normal cone of `[r, +∞)` at `r ≤ t`: `{0}` when `r < t` and `Iic 0` when `t = r`. -/
theorem mem_convexNormalCone_extendedScalarInterval_coe_top {r t v : ℝ}
    (ht : t ∈ BoxProjection.extendedScalarInterval (r : EReal) ⊤) :
    v ∈ VariationalAnalysis.convexNormalCone
        (BoxProjection.extendedScalarInterval (r : EReal) ⊤) t ↔
      (r < t → v = 0) ∧ (t = r → v ≤ 0) := by
  rw [BoxProjection.extendedScalarInterval_coe_top_eq_Ici] at ht ⊢
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [ht, true_and, Set.mem_Ici, RCLike.inner_apply, conj_trivial]
  constructor
  · intro hv
    refine ⟨fun hrt ↦ ?_, fun htr ↦ ?_⟩
    · have h1 := hv r le_rfl
      have h2 := hv (t + 1) (by linarith [show r ≤ t from ht])
      ring_nf at h2
      have hv_nonneg : 0 ≤ v := by
        by_contra hn
        have hpos : 0 < (r - t) * v := mul_pos_of_neg_of_neg (sub_neg.mpr hrt) (lt_of_not_ge hn)
        linarith
      linarith
    · have h2 := hv (r + 1) (by linarith)
      rw [htr] at h2
      ring_nf at h2
      linarith
  · rintro ⟨h_lt, h_eq⟩ y hy
    rcases eq_or_lt_of_le (show r ≤ t from ht) with rfl | hrt
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) (h_eq rfl)
    · rw [h_lt hrt, mul_zero]

/-- At any KKT solution `(x, y, lamPlus, lamMinus)` of a well-posed box-constrained LP,
`-(lamPlus - lamMinus)` belongs to the subdifferential `∂ I_{primalBox}(x)`. -/
theorem IsKKTSolution.neg_lam_mem_subdifferential_indicator_primalBox
    {P : LPBoxProblem m₁ m₂ n} (hBox : P.IsBoxWellPosed)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lamPlus lamMinus : Fin n → ℝ} (h : P.IsKKTSolution x y lamPlus lamMinus) :
    WithLp.toLp 2 (-(lamPlus - lamMinus)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (MonotoneOperator.indicatorEReal P.primalBox) x := by
  rw [P.mem_subdifferential_indicatorEReal_primalBox_iff]
  refine ⟨h.isPrimalFeasible.mem_primalBox, fun i ↦ ?_⟩
  have hx_i := P.mem_primalBox_iff.mp h.isPrimalFeasible.mem_primalBox i
  have hbox_i := P.isBoxWellPosed_iff.mp hBox i
  have hlp_nn := h.isDualFeasible.lamPlus_nonneg i
  have hlm_nn := h.isDualFeasible.lamMinus_nonneg i
  change -(lamPlus i - lamMinus i) ∈
    VariationalAnalysis.convexNormalCone
      (BoxProjection.extendedScalarInterval (P.l i) (P.u i)) (x i)
  cases hl_eq : P.l i with
  | top => exact False.elim (hbox_i.2.1 hl_eq)
  | bot =>
    have hlp0 : lamPlus i = 0 := h.isDualFeasible.lamPlus_eq_zero_of_eq_bot hl_eq
    cases hu_eq : P.u i with
    | bot => exact False.elim (hbox_i.2.2 hu_eq)
    | top =>
      have hlm0 : lamMinus i = 0 := h.isDualFeasible.lamMinus_eq_zero_of_eq_top hu_eq
      rw [mem_convexNormalCone_extendedScalarInterval_bot_top, hlp0, hlm0, sub_self, neg_zero]
    | coe s =>
      have hx_s : x i ∈ BoxProjection.extendedScalarInterval ⊥ (s : EReal) := by
        simpa [hl_eq, hu_eq] using hx_i
      rw [mem_convexNormalCone_extendedScalarInterval_bot_coe hx_s]
      have hcs_u := h.compSlack_upper (i := i) (by rw [hu_eq]; exact EReal.coe_ne_top s)
      rw [hu_eq, EReal.toReal_coe] at hcs_u
      refine ⟨fun hlt ↦ ?_, fun _ ↦ by linarith⟩
      have hlm0 : lamMinus i = 0 := (mul_eq_zero.mp hcs_u).resolve_right (sub_ne_zero.mpr hlt.ne')
      linarith
  | coe r =>
    cases hu_eq : P.u i with
    | bot => exact False.elim (hbox_i.2.2 hu_eq)
    | top =>
      have hx_r : x i ∈ BoxProjection.extendedScalarInterval (r : EReal) ⊤ := by
        simpa [hl_eq, hu_eq] using hx_i
      have hlm0 : lamMinus i = 0 := h.isDualFeasible.lamMinus_eq_zero_of_eq_top hu_eq
      rw [mem_convexNormalCone_extendedScalarInterval_coe_top hx_r]
      have hcs_l := h.compSlack_lower (i := i) (by rw [hl_eq]; exact EReal.coe_ne_bot r)
      rw [hl_eq, EReal.toReal_coe] at hcs_l
      refine ⟨fun hgt ↦ ?_, fun _ ↦ by linarith⟩
      have hlp0 : lamPlus i = 0 := (mul_eq_zero.mp hcs_l).resolve_right (sub_ne_zero.mpr hgt.ne')
      linarith
    | coe s =>
      have hrs : r ≤ s := by
        have hle := hbox_i.1
        rw [hl_eq, hu_eq, EReal.coe_le_coe_iff] at hle
        exact hle
      have hx_rs : x i ∈ BoxProjection.extendedScalarInterval (r : EReal) (s : EReal) := by
        simpa [hl_eq, hu_eq] using hx_i
      rw [mem_convexNormalCone_extendedScalarInterval_coe_coe hrs hx_rs]
      have hcs_l := h.compSlack_lower (i := i) (by rw [hl_eq]; exact EReal.coe_ne_bot r)
      have hcs_u := h.compSlack_upper (i := i) (by rw [hu_eq]; exact EReal.coe_ne_top s)
      rw [hl_eq, EReal.toReal_coe] at hcs_l
      rw [hu_eq, EReal.toReal_coe] at hcs_u
      refine ⟨fun ⟨hrt, hts⟩ ↦ ?_, fun ⟨htr, _⟩ ↦ ?_, fun ⟨hrt, hts⟩ ↦ ?_⟩
      · have hlp0 : lamPlus i = 0 := (mul_eq_zero.mp hcs_l).resolve_right (sub_ne_zero.mpr hrt.ne')
        have hlm0 : lamMinus i = 0 :=
          (mul_eq_zero.mp hcs_u).resolve_right (sub_ne_zero.mpr hts.ne')
        linarith
      · have hts_ne : s - x i ≠ 0 := by linarith
        have hlm0 : lamMinus i = 0 := (mul_eq_zero.mp hcs_u).resolve_right hts_ne
        linarith
      · have hrt_ne : x i - r ≠ 0 := by linarith
        have hlp0 : lamPlus i = 0 := (mul_eq_zero.mp hcs_l).resolve_right hrt_ne
        linarith

/-- Whenever `x ∈ P.primalBox` and `-lam ∈ ∂ I_{primalBox}(x)`, we have
`lam ∈ P.dualBoundCone`. -/
theorem mem_dualBoundCone_of_neg_mem_subdifferential_indicator_primalBox
    (P : LPBoxProblem m₁ m₂ n) {x : EuclideanSpace ℝ (Fin n)} {lam : Fin n → ℝ}
    (hx : x ∈ P.primalBox)
    (hsub : -(WithLp.toLp 2 lam) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (MonotoneOperator.indicatorEReal P.primalBox) x) :
    WithLp.toLp 2 lam ∈ P.dualBoundCone := by
  rw [P.mem_subdifferential_indicatorEReal_primalBox_iff] at hsub
  rw [P.mem_dualBoundCone_iff]
  intro i
  rw [mem_dualBoundInterval_iff]
  have hvi := (VariationalAnalysis.mem_convexNormalCone_iff.mp (hsub.2 i)).2
  simp only [RCLike.inner_apply, conj_trivial, PiLp.neg_apply] at hvi
  refine ⟨fun hli ↦ ?_, fun hui ↦ ?_⟩
  · have hy_mem : x i - 1 ∈ BoxProjection.extendedScalarInterval (P.l i) (P.u i) := by
      rw [BoxProjection.mem_extendedScalarInterval_iff, hli]
      refine ⟨bot_le, le_trans ?_ (P.mem_primalBox_iff.mp hx i).2⟩
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hineq := hvi (x i - 1) hy_mem
    ring_nf at hineq
    linarith
  · have hy_mem : x i + 1 ∈ BoxProjection.extendedScalarInterval (P.l i) (P.u i) := by
      rw [BoxProjection.mem_extendedScalarInterval_iff, hui]
      refine ⟨le_trans (P.mem_primalBox_iff.mp hx i).1 ?_, le_top⟩
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hineq := hvi (x i + 1) hy_mem
    ring_nf at hineq
    linarith

/-- Exact characterization of `P.dualBoundCone` under `P.IsBoxWellPosed`:
`Λ = ⋃ x ∈ X, -∂ I_X(x)`. -/
theorem dualBoundCone_eq_union_neg_subdifferential (P : LPBoxProblem m₁ m₂ n)
    (hBox : P.IsBoxWellPosed) :
    P.dualBoundCone =
      ⋃ x ∈ P.primalBox,
        {v : EuclideanSpace ℝ (Fin n) |
          -v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (MonotoneOperator.indicatorEReal P.primalBox) x} := by
  ext v
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hv
    have hcoord : ∀ i : Fin n, ∃ t : ℝ,
        t ∈ BoxProjection.extendedScalarInterval (P.l i) (P.u i) ∧
        -(v i) ∈ VariationalAnalysis.convexNormalCone
          (BoxProjection.extendedScalarInterval (P.l i) (P.u i)) t := by
      intro i
      have hbox_i := P.isBoxWellPosed_iff.mp hBox i
      have hvi := mem_dualBoundInterval_iff.mp (P.mem_dualBoundCone_iff.mp hv i)
      cases hl_eq : P.l i with
      | top => exact False.elim (hbox_i.2.1 hl_eq)
      | bot =>
        cases hu_eq : P.u i with
        | bot => exact False.elim (hbox_i.2.2 hu_eq)
        | top =>
          have hv0 : v i = 0 := le_antisymm (hvi.1 hl_eq) (hvi.2 hu_eq)
          refine ⟨0, ?_, ?_⟩
          · rw [BoxProjection.extendedScalarInterval_bot_top_eq_univ]
            trivial
          · rw [mem_convexNormalCone_extendedScalarInterval_bot_top, hv0, neg_zero]
        | coe s =>
          have hs_mem : s ∈ BoxProjection.extendedScalarInterval ⊥ (s : EReal) := by
            rw [BoxProjection.extendedScalarInterval_bot_coe_eq_Iic]
            exact le_rfl
          refine ⟨s, hs_mem, ?_⟩
          rw [mem_convexNormalCone_extendedScalarInterval_bot_coe hs_mem]
          exact ⟨fun hlt ↦ absurd hlt (lt_irrefl s), fun _ ↦ by linarith [hvi.1 hl_eq]⟩
      | coe r =>
        cases hu_eq : P.u i with
        | bot => exact False.elim (hbox_i.2.2 hu_eq)
        | top =>
          have hr_mem : r ∈ BoxProjection.extendedScalarInterval (r : EReal) ⊤ := by
            rw [BoxProjection.extendedScalarInterval_coe_top_eq_Ici]
            exact le_rfl
          refine ⟨r, hr_mem, ?_⟩
          rw [mem_convexNormalCone_extendedScalarInterval_coe_top hr_mem]
          exact ⟨fun hlt ↦ absurd hlt (lt_irrefl r), fun _ ↦ by linarith [hvi.2 hu_eq]⟩
        | coe s =>
          have hrs : r ≤ s := by
            have hle := hbox_i.1
            rw [hl_eq, hu_eq, EReal.coe_le_coe_iff] at hle
            exact hle
          by_cases hv_nn : 0 ≤ v i
          · have hr_mem : r ∈ BoxProjection.extendedScalarInterval (r : EReal) (s : EReal) := by
              rw [BoxProjection.extendedScalarInterval_coe_coe_eq_Icc]
              exact ⟨le_rfl, hrs⟩
            refine ⟨r, hr_mem, ?_⟩
            rw [mem_convexNormalCone_extendedScalarInterval_coe_coe hrs hr_mem]
            exact ⟨fun ⟨hlt, _⟩ ↦ absurd hlt (lt_irrefl r),
              fun _ ↦ by linarith, fun ⟨hlt, _⟩ ↦ absurd hlt (lt_irrefl r)⟩
          · have hs_mem : s ∈ BoxProjection.extendedScalarInterval (r : EReal) (s : EReal) := by
              rw [BoxProjection.extendedScalarInterval_coe_coe_eq_Icc]
              exact ⟨hrs, le_rfl⟩
            refine ⟨s, hs_mem, ?_⟩
            rw [mem_convexNormalCone_extendedScalarInterval_coe_coe hrs hs_mem]
            have hv_neg : v i < 0 := lt_of_not_ge hv_nn
            exact ⟨fun ⟨_, hlt⟩ ↦ absurd hlt (lt_irrefl s),
              fun ⟨hsr, hrs_lt⟩ ↦ absurd (hrs_lt.trans_eq hsr) (lt_irrefl r),
              fun _ ↦ by linarith⟩
    choose x hx_mem hx_norm using hcoord
    refine ⟨WithLp.toLp 2 x, P.mem_primalBox_iff.mpr hx_mem, ?_⟩
    rw [P.mem_subdifferential_indicatorEReal_primalBox_iff]
    exact ⟨P.mem_primalBox_iff.mpr hx_mem, fun i ↦ hx_norm i⟩
  · rintro ⟨x, hx, hsub⟩
    have hv' : -(WithLp.toLp 2 v.ofLp) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (MonotoneOperator.indicatorEReal P.primalBox) x := hsub
    exact P.mem_dualBoundCone_of_neg_mem_subdifferential_indicator_primalBox hx hv'

/-- Membership equivalence characterizing `P.dualBoundCone` via negated indicator subdifferentials
under `P.IsBoxWellPosed`. -/
theorem mem_dualBoundCone_iff_exists_neg_mem_subdifferential {P : LPBoxProblem m₁ m₂ n}
    (hBox : P.IsBoxWellPosed) {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ P.dualBoundCone ↔
      ∃ x ∈ P.primalBox,
        -v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (MonotoneOperator.indicatorEReal P.primalBox) x := by
  rw [P.dualBoundCone_eq_union_neg_subdifferential hBox]
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

end KKTAndLambda

end LPBoxProblem

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete nontrivial `LPBoxProblem 1 1 2`:
minimize `x₀ + 5 x₁` subject to `x₀ + 2 x₁ ≥ 4`, `x₀ + x₁ = 4`, `1 ≤ x₀ ≤ 4`, `0 ≤ x₁ < +∞`. -/
noncomputable def witnessLPProblem : LPBoxProblem 1 1 2 where
  G := Matrix.of fun _ j ↦ if j = 0 then 1 else 2
  h := fun _ ↦ 4
  A := Matrix.of fun _ _ ↦ 1
  b := fun _ ↦ 4
  c := ![1, 5]
  l := ![((1 : ℝ) : EReal), ((0 : ℝ) : EReal)]
  u := ![((4 : ℝ) : EReal), ⊤]

/-- Inequality matrix entry of `witnessLPProblem`. -/
@[simp, grind =]
lemma witnessLPProblem_G (i : Fin 1) (j : Fin 2) :
    witnessLPProblem.G i j = if j = 0 then 1 else 2 := by rfl

/-- Inequality right-hand side entry of `witnessLPProblem`. -/
@[simp, grind =]
lemma witnessLPProblem_h (i : Fin 1) : witnessLPProblem.h i = 4 := by rfl

/-- Equality matrix entry of `witnessLPProblem`. -/
@[simp, grind =]
lemma witnessLPProblem_A (i : Fin 1) (j : Fin 2) : witnessLPProblem.A i j = 1 := by rfl

/-- Equality right-hand side entry of `witnessLPProblem`. -/
@[simp, grind =]
lemma witnessLPProblem_b (i : Fin 1) : witnessLPProblem.b i = 4 := by rfl

/-- Cost vector of `witnessLPProblem`. -/
@[simp, grind =]
lemma witnessLPProblem_c : witnessLPProblem.c = ![1, 5] := by rfl

/-- Lower bound vector of `witnessLPProblem`. -/
@[simp, grind =]
lemma witnessLPProblem_l :
    witnessLPProblem.l = ![((1 : ℝ) : EReal), ((0 : ℝ) : EReal)] := by rfl

/-- Upper bound vector of `witnessLPProblem`. -/
@[simp, grind =]
lemma witnessLPProblem_u : witnessLPProblem.u = ![((4 : ℝ) : EReal), ⊤] := by rfl

/-- Primal KKT witness `x* = (4, 0)` for `witnessLPProblem`. -/
noncomputable def witnessPrimalX : EuclideanSpace ℝ (Fin 2) :=
  !₂[4, 0]

/-- Dual multiplier witness `y* = (1, 2)` (`y₀ = 1` for inequality, `y₁ = 2` for equality) for
`witnessLPProblem`. -/
noncomputable def witnessDualY : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))

/-- Lower-bound Lagrange multiplier witness `λ⁺ = (0, 1)` for `witnessLPProblem`. -/
def witnessLamPlus : Fin 2 → ℝ := ![0, 1]

/-- Upper-bound Lagrange multiplier witness `λ⁻ = (2, 0)` for `witnessLPProblem`. -/
def witnessLamMinus : Fin 2 → ℝ := ![2, 0]

/-- `witnessLPProblem` satisfies `IsBoxWellPosed`. -/
theorem witnessLPProblem_isBoxWellPosed : witnessLPProblem.IsBoxWellPosed := by
  rw [LPBoxProblem.isBoxWellPosed_iff]
  intro i
  fin_cases i
  · exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_ne_top 1, EReal.coe_ne_bot 4⟩
  · exact ⟨le_top, EReal.coe_ne_top 0, top_ne_bot⟩

/-- `(witnessPrimalX, witnessDualY, witnessLamPlus, witnessLamMinus)` is a KKT solution of
`witnessLPProblem`, exhibiting strict non-vacuity across finite bounds, half-infinite bounds, active
inequality constraints, and equality constraints. -/
theorem witnessLPProblem_isKKTSolution :
    witnessLPProblem.IsKKTSolution witnessPrimalX witnessDualY witnessLamPlus witnessLamMinus := by
  rw [LPBoxProblem.isKKTSolution_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [LPBoxProblem.isPrimalFeasible_iff]
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i
      simp [witnessLPProblem, witnessPrimalX, Matrix.mulVec, dotProduct]
    · ext i
      fin_cases i
      simp [witnessLPProblem, witnessPrimalX, Matrix.mulVec, dotProduct]
    · rw [LPBoxProblem.mem_primalBox_iff]
      intro i
      fin_cases i
      · change ((1 : ℝ) : EReal) ≤ ((4 : ℝ) : EReal) ∧ ((4 : ℝ) : EReal) ≤ ((4 : ℝ) : EReal)
        rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
        norm_num
      · change ((0 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) ∧ ((0 : ℝ) : EReal) ≤ ⊤
        exact ⟨le_rfl, le_top⟩
  · refine LPBoxProblem.IsDualFeasible.mk' ?_ (fun i ↦ ?_) (fun i hi ↦ ?_)
      (fun i hi ↦ ?_) ?_
    · rw [LPBoxProblem.mem_dualCone_iff]
      intro i
      fin_cases i
      simp [witnessDualY]
    · fin_cases i <;> simp [witnessLamPlus, witnessLamMinus]
    · fin_cases i <;>
        · dsimp [witnessLPProblem] at hi
          exact False.elim (EReal.coe_ne_bot _ hi)
    · fin_cases i
      · simp [witnessLPProblem] at hi
      · rfl
    · ext j
      fin_cases j
      · simp [LPBoxProblem.K_transpose_mulVec, witnessLPProblem, witnessDualY,
          witnessLamPlus, witnessLamMinus, Matrix.mulVec, dotProduct]
      · simp [LPBoxProblem.K_transpose_mulVec, witnessLPProblem, witnessDualY,
          witnessLamPlus, witnessLamMinus, Matrix.mulVec, dotProduct]
        norm_num
  · intro i
    fin_cases i
    simp [witnessLPProblem, witnessPrimalX, Matrix.mulVec, dotProduct]
  · intro i hi
    fin_cases i
    · simp [witnessLamPlus]
    · simp [witnessLPProblem, witnessPrimalX]
  · intro i hi
    fin_cases i
    · simp [witnessLPProblem, witnessPrimalX]
    · exact False.elim (hi rfl)

/-- Primal optimality of `witnessPrimalX` for `witnessLPProblem`. -/
theorem witnessLPProblem_primalOptimal :
    witnessLPProblem.IsPrimalOptimal witnessPrimalX :=
  witnessLPProblem_isKKTSolution.primalOptimal

/-- Dual optimality of `(witnessDualY, witnessLamPlus, witnessLamMinus)` for `witnessLPProblem`. -/
theorem witnessLPProblem_dualOptimal :
    witnessLPProblem.IsDualOptimal witnessDualY witnessLamPlus witnessLamMinus :=
  witnessLPProblem_isKKTSolution.dualOptimal

/-- Zero duality gap (`cᵀ x* = dualObj = 4`) on `witnessLPProblem`. -/
theorem witnessLPProblem_dualityGap_eq_zero :
    witnessLPProblem.c ⬝ᵥ witnessPrimalX.ofLp =
      witnessLPProblem.dualObj witnessDualY witnessLamPlus witnessLamMinus :=
  witnessLPProblem_isKKTSolution.dualityGap_eq_zero

/-- Negated bound multiplier witness `-(λ⁺ - λ⁻) ∈ ∂ I_X(x*)` on `witnessLPProblem`. -/
theorem witnessLPProblem_neg_lam_mem_subdifferential :
    WithLp.toLp 2 (-(witnessLamPlus - witnessLamMinus)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (MonotoneOperator.indicatorEReal witnessLPProblem.primalBox) witnessPrimalX :=
  witnessLPProblem_isKKTSolution.neg_lam_mem_subdifferential_indicator_primalBox
    witnessLPProblem_isBoxWellPosed

end NonVacuityWitness

end Papers.arxiv_2508_08062

end
