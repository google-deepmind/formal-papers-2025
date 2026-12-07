module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Tanja Neder, "An adaptive
   proximal safeguarded augmented Lagrangian method for nonsmooth DC problems with convex
   constraints", arXiv:2505.15369 (arXiv:2505.15369v4), https://arxiv.org/abs/2505.15369v4, DOI:
   https://doi.org/10.46298/jnsao-2026-15731. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15369.ConstraintQualifications
public import Papers.arxiv_2505_15369.Subproblem

import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
import PaperLib.Optimization.VariationalAnalysis.MoreauRockafellar
import PaperLib.Optimization.VariationalAnalysis.ScalarChainRule
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Unbounded-Parameter Convergence, Main Convergence Theorem, and Non-Vacuity Witness

Feasibility-penalty convexity and subdifferential calculus, unbounded proximal-parameter
convergence (`σ_k → ∞` or `ρ_k → ∞`), the combined bounded/unbounded global convergence theorem,
unconditional generalized KKT subsequence corollaries under the modified Slater constraint
qualification, and a concrete nonsmooth nonconvex non-vacuity witness for Kanzow and Neder, *An
adaptive proximal safeguarded augmented Lagrangian method for nonsmooth DC problems with convex
constraints* (`arXiv:2505.15369v4`, JNSAO Vol. 6, 2026, DOI: `10.46298/jnsao-2026-15731`),
proved under standard Lean axioms inside `namespace Papers.arxiv_2505_15369`.

## Main declarations

* `Papers.arxiv_2505_15369.DCProblem.feasibilityPenalty`,
  `Papers.arxiv_2505_15369.DCProblem.convexOn_feasibilityPenalty`,
  `Papers.arxiv_2505_15369.DCProblem.subdifferential_feasibilityPenalty`,
  `Papers.arxiv_2505_15369.DCProblem.subdifferential_feasibilityPenalty_add_indicator` —
  squared-norm constraint-violation penalty, convexity, and exact subdifferential formulas.
* `Papers.arxiv_2505_15369.PsALMDCIterates.tendsto_norm_x_sub_zero_of_tendsto_sigma_atTop`,
  `Papers.arxiv_2505_15369.PsALMDCIterates.exists_feasible_clusterPt_of_tendsto_sigma_atTop`,
  `Papers.arxiv_2505_15369.PsALMDCIterates.convergence_unbounded`,
  `Papers.arxiv_2505_15369.PsALMDCIterates.convergence_unbounded_of_tendsto_rho`,
  `Papers.arxiv_2505_15369.PsALMDCIterates.convergence_unbounded_of_mscq` — step-norm
  vanishing, feasible cluster-point existence, and primal-dual generalized KKT convergence when
  `σ_k → ∞` (or `ρ_k → ∞`).
* `Papers.arxiv_2505_15369.PsALMDCIterates.main_convergence`,
  `Papers.arxiv_2505_15369.PsALMDCIterates.exists_generalizedKKT_subseq_of_mscq`,
  `Papers.arxiv_2505_15369.PsALMDCIterates.exists_generalizedKKT_subseq_of_isCompact_of_mscq`
  — combined global convergence theorem and exhaustive bounded/unbounded dichotomy corollaries.
* `Papers.arxiv_2505_15369.nonvacuity_witness_dcProblem_2_2_1` — concrete nonsmooth, genuinely
  nonconvex DC problem on `ℝ²` with equality, nonlinear convex inequality, and compact box
  constraints paired with a non-scalar SPD proximal configuration satisfying all hypotheses.

## Source correspondence

Anchored to `psALMDC_jnsao.tex` (`arXiv:2505.15369v4`):
* Main global convergence theorem (`\label{thm: convergence_bounded}`, lines 782–788) —
  `PsALMDCIterates.main_convergence`.
* Unbounded-parameter proof Steps 1–5 (lines 843–934), including the feasibility-penalty
  subdifferential identity (lines 903–910) — `DCProblem.feasibilityPenalty`,
  `DCProblem.subdifferential_feasibilityPenalty`,
  `DCProblem.subdifferential_feasibilityPenalty_add_indicator`,
  `PsALMDCIterates.tendsto_norm_x_sub_zero_of_tendsto_sigma_atTop`,
  `PsALMDCIterates.exists_feasible_clusterPt_of_tendsto_sigma_atTop`,
  `PsALMDCIterates.convergence_unbounded`.
* Compactness of `C` remark (lines 936–937) —
  `PsALMDCIterates.exists_generalizedKKT_subseq_of_isCompact_of_mscq`.

## Formalization Notes

None in this module.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2505_15369

/-! ### Private Analytic, Algebraic, and Sequential Helpers -/

private lemma subdifferential_coe_add {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : ConvexOn ℝ Set.univ f₁) (hf₂ : ConvexOn ℝ Set.univ f₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ ((f₁ z + f₂ z : ℝ) : EReal)) x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (f₁ z : EReal)) x +
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (f₂ z : EReal)) x := by
  have hcont₂ : ContinuousAt (fun z ↦ (f₂ z : EReal)) x :=
    (continuous_coe_real_ereal.comp
      (continuousOn_univ.mp (hf₂.continuousOn isOpen_univ))).continuousAt
  rw [show (fun z ↦ ((f₁ z + f₂ z : ℝ) : EReal)) =
      (fun z ↦ (f₁ z : EReal)) + fun z ↦ (f₂ z : EReal) from funext fun z ↦ EReal.coe_add _ _]
  exact VariationalAnalysis.subdifferential_add_eq_of_continuousAt
    (VariationalAnalysis.isProperConvex_coe_of_convexOn hf₁)
    (VariationalAnalysis.isProperConvex_coe_of_convexOn hf₂)
    ⟨EReal.coe_ne_top _, EReal.coe_ne_top _⟩ hcont₂ x

private lemma sum_smul_mem_sum_smul_set {n m : ℕ} (lam : Fin m → ℝ)
    (ω : Fin m → EuclideanSpace ℝ (Fin n)) (S : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hω : ∀ i, ω i ∈ S i) :
    (∑ i : Fin m, lam i • ω i) ∈ ∑ i : Fin m, lam i • S i := by
  classical
  have hmem : ∀ I : Finset (Fin m), (∑ i ∈ I, lam i • ω i) ∈ ∑ i ∈ I, lam i • S i := fun I ↦ by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert a K ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact Set.add_mem_add (Set.smul_mem_smul_set (hω a)) ih
  exact hmem Finset.univ

private lemma tendsto_finset_sum_nhds {ι E : Type*} [NormedAddCommGroup E] (I : Finset ι)
    {f : ι → ℕ → E} {g : ι → E} (hf : ∀ i ∈ I, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun j ↦ ∑ i ∈ I, f i j) atTop (𝓝 (∑ i ∈ I, g i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a K ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a K)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isBounded_range_fin_pi {m n : ℕ} {f : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i, Bornology.IsBounded (Set.range fun k ↦ f k i)) :
    Bornology.IsBounded (Set.range f) := by
  choose C hC using fun i ↦
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp (hf i)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨∑ i : Fin m, max (C i) 0, fun _ ⟨k, hk⟩ ↦ ?_⟩
  rw [← hk, Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ le_max_right (C i) 0)).mpr
    fun i ↦ ((by simpa [Metric.mem_closedBall, dist_zero_right] using hC i ⟨k, rfl⟩ :
      ‖f k i‖ ≤ C i).trans (le_max_left (C i) 0)).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (C j) 0) (Finset.mem_univ i))

private lemma isBounded_range_comp_continuous {X Y : Type*} [PseudoMetricSpace X]
    [ProperSpace X] [PseudoMetricSpace Y] {u : ℕ → X} {f : X → Y}
    (hu : Bornology.IsBounded (Set.range u)) (hf : Continuous f) :
    Bornology.IsBounded (Set.range fun k ↦ f (u k)) :=
  (hu.isCompact_closure.image hf).isBounded.subset fun _ ⟨k, hk⟩ ↦
    hk ▸ ⟨u k, subset_closure ⟨k, rfl⟩, rfl⟩

private lemma tendsto_smul_comp_zero_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : ℕ → ℕ) {a : ℕ → ℝ} {b : ℕ → E}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Bornology.IsBounded (Set.range b)) :
    Tendsto (fun j ↦ a j • b (φ j)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hb
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hle : ∀ j, ‖a j • b (φ j)‖ ≤ |a j| * max B 0 := fun j ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    have hbj : ‖b (φ j)‖ ≤ max B 0 :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hB ⟨φ j, rfl⟩ :
        ‖b (φ j)‖ ≤ B).trans (le_max_left B 0)
    exact mul_le_mul_of_nonneg_left hbj (abs_nonneg _)
  have hrhs : Tendsto (fun j ↦ |a j| * max B 0) atTop (𝓝 0) := by
    simpa using ((continuous_abs.tendsto 0).comp ha).mul_const (max B 0)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hrhs

private lemma tendsto_max_zero {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun j ↦ max 0 (f j)) atTop (𝓝 (max 0 a)) :=
  ((continuous_const.max continuous_id : Continuous fun t : ℝ ↦ max 0 t).tendsto a).comp hf

private lemma mapClusterPt_of_strictMono_tendsto {X : Type*} [TopologicalSpace X]
    {u : ℕ → X} {φ : ℕ → ℕ} {x : X} (hφ : StrictMono φ)
    (hu : Tendsto (fun j ↦ u (φ j)) atTop (𝓝 x)) :
    MapClusterPt x atTop u :=
  MapClusterPt.of_comp hφ.tendsto_atTop (ClusterPt.of_le_nhds' hu Filter.map_neBot)

private lemma exists_strictMono_of_forall_exists_ge {P : ℕ → Prop} (h : ∀ N, ∃ k ≥ N, P k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, P (φ j) := by
  let step : ℕ → ℕ := fun N ↦ (h N).choose
  have hge : ∀ N, N ≤ step N := fun N ↦ (h N).choose_spec.1
  have hp : ∀ N, P (step N) := fun N ↦ (h N).choose_spec.2
  let φ : ℕ → ℕ := fun j ↦ Nat.rec (step 0) (fun _ prev ↦ step (prev + 1)) j
  refine ⟨φ, strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le (hge (φ j + 1)), fun j ↦ ?_⟩
  rcases j with _ | _ <;> exact hp _

private lemma exists_strictMono_ge_and_gt {f : ℕ → ℝ} (J₀ : ℕ)
    (h : ∀ (N : ℕ) (B : ℝ), ∃ j ≥ N, B < f j) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ (∀ k : ℕ, J₀ ≤ ν k) ∧ ∀ k : ℕ, (k : ℝ) + 1 < f (ν k) := by
  let step : ℕ → ℕ → ℕ := fun prev k ↦ (h prev ((k : ℝ) + 1)).choose
  have hge : ∀ prev k : ℕ, prev ≤ step prev k :=
    fun prev k ↦ (h prev ((k : ℝ) + 1)).choose_spec.1
  have hgt : ∀ prev k : ℕ, (k : ℝ) + 1 < f (step prev k) :=
    fun prev k ↦ (h prev ((k : ℝ) + 1)).choose_spec.2
  let ν : ℕ → ℕ := fun k ↦ Nat.rec (step J₀ 0) (fun m prev ↦ step (prev + 1) (m + 1)) k
  have hsucc : ∀ k, ν k < ν (k + 1) := fun k ↦ Nat.lt_of_succ_le (hge (ν k + 1) (k + 1))
  refine ⟨ν, strictMono_nat_of_lt_succ hsucc, fun k ↦ ?_, fun k ↦ ?_⟩
  · induction k with
    | zero => exact hge J₀ 0
    | succ m ih => exact le_trans ih (hsucc m).le
  · rcases k with _ | m
    · simpa [ν] using hgt J₀ 0
    · simpa [ν, Nat.cast_add, Nat.cast_one] using hgt (ν m + 1) (m + 1)

/-! ### Feasibility-Penalty Convexity and Subdifferential Calculus -/

namespace DCProblem

variable {n m p : ℕ} (P : DCProblem n m p)

/-- Squared-norm feasibility-violation penalty
`(1 / 2) * ‖A z - b‖ ^ 2 + (1 / 2) * ‖max {0, c(z)}‖ ^ 2` for problem `P`. -/
noncomputable def feasibilityPenalty (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖P.eqMap z‖ ^ 2 + (1 / 2 : ℝ) * ‖vecPosPart (P.ineqVec z)‖ ^ 2

/-- Unapplied unfolding lemma for `DCProblem.feasibilityPenalty`. -/
lemma feasibilityPenalty_def :
    P.feasibilityPenalty =
      fun z ↦ (1 / 2 : ℝ) * ‖P.eqMap z‖ ^ 2 + (1 / 2 : ℝ) * ‖vecPosPart (P.ineqVec z)‖ ^ 2 :=
  (rfl)

@[simp, grind =]
lemma feasibilityPenalty_apply (z : EuclideanSpace ℝ (Fin n)) :
    P.feasibilityPenalty z =
      (1 / 2 : ℝ) * ‖P.eqMap z‖ ^ 2 + (1 / 2 : ℝ) * ‖vecPosPart (P.ineqVec z)‖ ^ 2 :=
  (rfl)

/-- Nonnegativity of `P.feasibilityPenalty z` for every `z ∈ ℝⁿ`. -/
lemma feasibilityPenalty_nonneg (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ P.feasibilityPenalty z := by
  rw [feasibilityPenalty_apply]; positivity

/-- On the constraint set `P.C`, the feasibility penalty vanishes if and only if `z` belongs to
`P.feasibleSet`. -/
lemma feasibilityPenalty_eq_zero_iff_mem_feasibleSet {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ P.C) :
    P.feasibilityPenalty z = 0 ↔ z ∈ P.feasibleSet := by
  rw [feasibilityPenalty_apply, P.mem_feasibleSet_iff]
  refine ⟨fun h0 ↦ ⟨hz, fun i ↦ ?_, ?_⟩, fun ⟨_, hc, heq⟩ ↦ ?_⟩
  · have hpos_zero : vecPosPart (P.ineqVec z) = 0 := norm_eq_zero.mp
      (by nlinarith [sq_nonneg ‖P.eqMap z‖, norm_nonneg (vecPosPart (P.ineqVec z))])
    have hi : max 0 (P.c i z) = 0 := by
      simpa [vecPosPart_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hpos_zero
    linarith [le_max_right 0 (P.c i z)]
  · exact norm_eq_zero.mp
      (by nlinarith [sq_nonneg ‖vecPosPart (P.ineqVec z)‖, norm_nonneg (P.eqMap z)])
  · have hpos_zero : vecPosPart (P.ineqVec z) = 0 := by
      ext i; simp [vecPosPart_apply, max_eq_left (hc i)]
    simp [heq, hpos_zero]

private lemma convexOn_and_hasGradientAt_half_norm_eqMap_sq :
    ConvexOn ℝ Set.univ (fun z ↦ (1 / 2 : ℝ) * ‖P.eqMap z‖ ^ 2) ∧
      ∀ x, HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ‖P.eqMap z‖ ^ 2)
        (P.eqMatTransposeVec (P.eqMap x)) x := by
  have hdecomp : ∀ x y : EuclideanSpace ℝ (Fin n),
      (1 / 2 : ℝ) * ‖P.eqMap y‖ ^ 2 - (1 / 2 : ℝ) * ‖P.eqMap x‖ ^ 2 -
        ⟪P.eqMatTransposeVec (P.eqMap x), y - x⟫_ℝ =
      (1 / 2 : ℝ) * ‖P.eqMatVec (y - x)‖ ^ 2 := fun x y ↦ by
    have heq_y : P.eqMap y = P.eqMap x + P.eqMatVec (y - x) := by
      rw [← P.eqMap_sub_eqMap y x]; abel
    rw [heq_y, norm_add_sq_real, P.inner_eqMatTransposeVec]; ring
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun x ↦ ?_⟩
  · simp only [smul_eq_mul]; set w := a • x + b • y
    have hx : 0 ≤ (1 / 2 : ℝ) * ‖P.eqMap x‖ ^ 2 - (1 / 2 : ℝ) * ‖P.eqMap w‖ ^ 2 -
        ⟪P.eqMatTransposeVec (P.eqMap w), x - w⟫_ℝ := by rw [hdecomp]; positivity
    have hy : 0 ≤ (1 / 2 : ℝ) * ‖P.eqMap y‖ ^ 2 - (1 / 2 : ℝ) * ‖P.eqMap w‖ ^ 2 -
        ⟪P.eqMatTransposeVec (P.eqMap w), y - w⟫_ℝ := by rw [hdecomp]; positivity
    have hcomb : a • (x - w) + b • (y - w) = 0 := by
      calc a • (x - w) + b • (y - w) = (a • x + b • y) - (a + b) • w := by
            rw [smul_sub, smul_sub, add_smul]; abel
        _ = w - (a + b) • w := rfl
        _ = 0 := by rw [hab, one_smul, sub_self]
    have hinner0 : a * ⟪P.eqMatTransposeVec (P.eqMap w), x - w⟫_ℝ +
        b * ⟪P.eqMatTransposeVec (P.eqMap w), y - w⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
        inner_zero_right]
    have hpw : (a + b) * ((1 / 2 : ℝ) * ‖P.eqMap w‖ ^ 2) = (1 / 2 : ℝ) * ‖P.eqMap w‖ ^ 2 := by
      rw [hab, one_mul]
    nlinarith [mul_nonneg ha hx, mul_nonneg hb hy]
  · let L := (Matrix.toEuclideanLin P.A).toContinuousLinearMap
    rw [hasGradientAt_iff_tendsto]
    have hbound : ∀ y, ‖y - x‖⁻¹ * ‖(1 / 2 : ℝ) * ‖P.eqMap y‖ ^ 2 -
        (1 / 2 : ℝ) * ‖P.eqMap x‖ ^ 2 - ⟪P.eqMatTransposeVec (P.eqMap x), y - x⟫_ℝ‖ ≤
        ((1 / 2 : ℝ) * ‖L‖ ^ 2) * ‖y - x‖ := fun y ↦ by
      rw [hdecomp x y, Real.norm_of_nonneg (by positivity)]
      rcases eq_or_ne ‖y - x‖ 0 with h0 | hne
      · rw [h0, inv_zero, zero_mul, mul_zero]
      · have hL : ‖P.eqMatVec (y - x)‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖y - x‖ ^ 2 := by
          rw [P.eqMatVec_def, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (y - x)) 2
        have hmul : (1 / 2 : ℝ) * ‖P.eqMatVec (y - x)‖ ^ 2 ≤
            ((1 / 2 : ℝ) * ‖L‖ ^ 2) * ‖y - x‖ ^ 2 := by linarith
        exact (mul_le_mul_of_nonneg_left hmul
          (inv_nonneg.mpr (norm_nonneg _))).trans_eq (by field_simp [hne])
    have hrhs : Tendsto (fun y ↦ ((1 / 2 : ℝ) * ‖L‖ ^ 2) * ‖y - x‖) (𝓝 x) (𝓝 0) :=
      (show ((1 / 2 : ℝ) * ‖L‖ ^ 2) * ‖x - x‖ = 0 by simp) ▸
        (((continuous_id.sub continuous_const).norm).const_mul _).tendsto x
    exact squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
      hbound hrhs

private lemma convexOn_half_max_zero_c_sq (i : Fin m) :
    ConvexOn ℝ Set.univ (fun z ↦ (1 / 2 : ℝ) * (max 0 (P.c i z)) ^ 2) := by
  simpa using (VariationalAnalysis.convexOn_and_subdifferential_half_div_max_zero_sq
    (P.hc i) zero_lt_one 0).1

private lemma convexOn_sum_half_max_zero_c_sq :
    ConvexOn ℝ Set.univ (fun z ↦ ∑ i : Fin m, (1 / 2 : ℝ) * (max 0 (P.c i z)) ^ 2) := by
  simpa only [one_mul] using Optimization.convexOn_finset_sum_mul (C := Set.univ) convex_univ
    Finset.univ (p := fun _ : Fin m ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
    (f := fun i z ↦ (1 / 2 : ℝ) * (max 0 (P.c i z)) ^ 2) (fun i _ ↦ P.convexOn_half_max_zero_c_sq i)

private lemma feasibilityPenalty_eq_sum (z : EuclideanSpace ℝ (Fin n)) :
    P.feasibilityPenalty z =
      (1 / 2 : ℝ) * ‖P.eqMap z‖ ^ 2 + ∑ i : Fin m, (1 / 2 : ℝ) * (max 0 (P.c i z)) ^ 2 := by
  rw [feasibilityPenalty_apply, norm_vecPosPart_sq, Finset.mul_sum]; simp only [P.ineqVec_apply]

/-- Global convexity of the feasibility-violation penalty `P.feasibilityPenalty`. -/
theorem convexOn_feasibilityPenalty : ConvexOn ℝ Set.univ P.feasibilityPenalty := by
  rw [funext P.feasibilityPenalty_eq_sum]
  exact P.convexOn_and_hasGradientAt_half_norm_eqMap_sq.1.add P.convexOn_sum_half_max_zero_c_sq

/-- Exact convex subdifferential formula for the feasibility-violation penalty:
`∂(feasibilityPenalty)(x) = {Aᵀ(A x - b)} + ∑ i, max {0, c_i(x)} • ∂c_i(x)`. -/
theorem subdifferential_feasibilityPenalty (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (P.feasibilityPenalty z : EReal)) x =
      {P.eqMatTransposeVec (P.eqMap x)} +
        ∑ i : Fin m, max 0 (P.c i x) •
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (P.c i z : EReal)) x := by
  have heq_part := P.convexOn_and_hasGradientAt_half_norm_eqMap_sq
  have heq : (fun z ↦ (P.feasibilityPenalty z : EReal)) = fun z ↦
      ((((1 / 2 : ℝ) * ‖P.eqMap z‖ ^ 2 +
        ∑ i : Fin m, (1 / 2 : ℝ) * (max 0 (P.c i z)) ^ 2 : ℝ)) : EReal) :=
    funext fun z ↦ congrArg (fun r : ℝ ↦ (r : EReal)) (P.feasibilityPenalty_eq_sum z)
  rw [heq, subdifferential_coe_add heq_part.1 P.convexOn_sum_half_max_zero_c_sq x,
    VariationalAnalysis.subdifferential_coe_eq_singleton_of_hasGradientAt heq_part.1
      (heq_part.2 x)]
  congr 1
  simpa only [one_mul, one_smul, VariationalAnalysis.subdifferential_half_max_zero_sq (P.hc _) x]
    using VariationalAnalysis.subdifferential_finset_sum_nonneg_mul
      (H := EuclideanSpace ℝ (Fin n)) Finset.univ
      (φ := fun i z ↦ (1 / 2 : ℝ) * (max 0 (P.c i z)) ^ 2)
      (fun i _ ↦ P.convexOn_half_max_zero_c_sq i)
      (lam := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) x

/-- Exact convex subdifferential formula for the indicator-penalized feasibility objective
`feasibilityPenalty + δ_C`:
`∂(feasibilityPenalty + δ_C)(x) = {Aᵀ(A x - b)} + ∑ i, max {0, c_i(x)} • ∂c_i(x) + N_C(x)`. -/
theorem subdifferential_feasibilityPenalty_add_indicator (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (P.feasibilityPenalty z : EReal) + Optimization.erealIndicator P.C z) x =
      {P.eqMatTransposeVec (P.eqMap x)} +
        (∑ i : Fin m, max 0 (P.c i x) •
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (P.c i z : EReal)) x) +
        Optimization.normalCone P.C x := by
  obtain ⟨x₀, hx₀⟩ := P.hC_nonempty
  have hcont : ContinuousAt (fun z ↦ (P.feasibilityPenalty z : EReal)) x₀ :=
    (continuous_coe_real_ereal.comp (continuousOn_univ.mp
      (P.convexOn_feasibilityPenalty.continuousOn isOpen_univ))).continuousAt
  have hswap : (fun z ↦ (P.feasibilityPenalty z : EReal) + Optimization.erealIndicator P.C z) =
      Optimization.erealIndicator P.C + fun z ↦ (P.feasibilityPenalty z : EReal) :=
    funext fun _ ↦ add_comm _ _
  rw [hswap, VariationalAnalysis.subdifferential_add_eq_of_continuousAt
    (VariationalAnalysis.isProperConvex_erealIndicator P.hC_nonempty P.hC_convex)
    (VariationalAnalysis.isProperConvex_coe_of_convexOn P.convexOn_feasibilityPenalty)
    ⟨by simpa using hx₀, EReal.coe_ne_top _⟩ hcont x, ← Optimization.erealSubdifferential_def,
    Optimization.erealSubdifferential_erealIndicator_eq_normalCone,
    add_comm (Optimization.normalCone P.C x), P.subdifferential_feasibilityPenalty x]

end DCProblem

/-! ### Unbounded-Parameter Convergence and Combined Global Convergence -/

namespace PsALMDCIterates

variable {n m p : ℕ} {P : DCProblem n m p} {alg : PsALMDC n m p}

private lemma scaled_lam_eq_max (iter : PsALMDCIterates P alg) {c : ℝ} (hc : 0 ≤ c) (k : ℕ)
    (i : Fin m) :
    c * iter.lam (k + 1) i =
      max 0 (c * iter.u k i + (c * iter.rho k) * P.c i (iter.x (k + 1))) := by
  rw [iter.hlam_succ k, vecPosPart_apply, PiLp.add_apply, PiLp.smul_apply, P.ineqVec_apply,
    smul_eq_mul, mul_max_of_nonneg _ _ hc, mul_zero]; ring_nf

private lemma mem_normalCone_of_scaled_subproblem (iter : PsALMDCIterates P alg)
    {tSeq : ℕ → EuclideanSpace ℝ (Fin n)} {ωSeq : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hn_mem : ∀ k, -(tSeq k - iter.s k + P.eqMatTransposeVec (iter.mu (k + 1)) +
        (∑ i : Fin m, iter.lam (k + 1) i • ωSeq k i) +
        iter.sigma k • matMulVec (alg.Q k) (iter.x (k + 1) - iter.x k)) ∈
      Optimization.normalCone P.C (iter.x (k + 1)))
    (ξ : ℕ → ℕ) {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j)
    {xLim tsLim muLim lamLim proxLim : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto (fun j ↦ iter.x (ξ j + 1)) atTop (𝓝 xLim))
    (hts : Tendsto (fun j ↦ c j • (tSeq (ξ j) - iter.s (ξ j))) atTop (𝓝 tsLim))
    (hmu : Tendsto (fun j ↦ c j • P.eqMatTransposeVec (iter.mu (ξ j + 1))) atTop (𝓝 muLim))
    (hlam : Tendsto (fun j ↦ ∑ i : Fin m, (c j * iter.lam (ξ j + 1) i) • ωSeq (ξ j) i)
      atTop (𝓝 lamLim))
    (hprox : Tendsto (fun j ↦
        c j • (iter.sigma (ξ j) • matMulVec (alg.Q (ξ j)) (iter.x (ξ j + 1) - iter.x (ξ j))))
      atTop (𝓝 proxLim)) :
    xLim ∈ P.C ∧ -(tsLim + muLim + lamLim + proxLim) ∈ Optimization.normalCone P.C xLim := by
  have hw_lim : Tendsto (fun j ↦ c j •
      (-(tSeq (ξ j) - iter.s (ξ j) + P.eqMatTransposeVec (iter.mu (ξ j + 1)) +
          (∑ i : Fin m, iter.lam (ξ j + 1) i • ωSeq (ξ j) i) +
          iter.sigma (ξ j) • matMulVec (alg.Q (ξ j)) (iter.x (ξ j + 1) - iter.x (ξ j)))))
      atTop (𝓝 (-(tsLim + muLim + lamLim + proxLim))) :=
    ((((hts.add hmu).add hlam).add hprox).neg).congr fun j ↦ by
      simp only [smul_neg, smul_add, Finset.smul_sum, smul_smul]
  exact P.mem_normalCone_C_of_tendsto hx hw_lim fun j ↦
    Optimization.smul_mem_normalCone (hc j) (hn_mem (ξ j))

private lemma tendsto_rho_div_sigma_zero (iter : PsALMDCIterates P alg)
    (hσ : Tendsto iter.sigma atTop atTop) :
    Tendsto (fun k ↦ iter.rho k / iter.sigma k) atTop (𝓝 0) := by
  have hexp_pos : 0 < 1 - alg.γ := sub_pos.mpr alg.hγ.2
  have hrpow_top : Tendsto (fun k ↦ (iter.sigma k) ^ (1 - alg.γ)) atTop atTop := by
    rw [tendsto_atTop_atTop] at hσ ⊢; intro b
    by_cases hb : b ≤ 0
    · exact ⟨0, fun k _ ↦ hb.trans (Real.rpow_pos_of_pos (iter.sigma_pos k) _).le⟩
    · push Not at hb; obtain ⟨k₀, hk₀⟩ := hσ (b ^ (1 - alg.γ)⁻¹)
      refine ⟨k₀, fun k hk ↦ ?_⟩
      have hle := Real.rpow_le_rpow (Real.rpow_nonneg hb.le _) (hk₀ k hk) hexp_pos.le
      rwa [← Real.rpow_mul hb.le, inv_mul_cancel₀ hexp_pos.ne', Real.rpow_one] at hle
  refine (tendsto_inv_atTop_zero.comp hrpow_top).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]; have hpos := iter.sigma_pos k
  rw [iter.rho_eq_rpow k, ← Real.rpow_neg hpos.le,
    show -(1 - alg.γ) = alg.γ - 1 by ring, Real.rpow_sub hpos, Real.rpow_one]

/-- When `{x^k}` is bounded and `σ_k → ∞`, the full sequence of primal step norms
`‖x^{k+1} - x^k‖` converges to `0`. -/
theorem tendsto_norm_x_sub_zero_of_tendsto_sigma_atTop (iter : PsALMDCIterates P alg)
    (hx : Bornology.IsBounded (Set.range iter.x))
    (hσ : Tendsto iter.sigma atTop atTop) :
    Tendsto (fun k ↦ ‖iter.x (k + 1) - iter.x k‖) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot; obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨φ₀, hφ₀_mono, hφ₀_ge⟩ := exists_strictMono_of_forall_exists_ge
    (P := fun k ↦ ε ≤ ‖iter.x (k + 1) - iter.x k‖) fun N ↦ by
      obtain ⟨k, hk_ge, hk_dist⟩ := hfreq N
      exact ⟨k, hk_ge, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk_dist⟩
  have hx_succ_bdd : Bornology.IsBounded (Set.range fun k ↦ iter.x (k + 1)) :=
    hx.subset (by rintro _ ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩)
  let qSeq : ℕ → Fin n → Fin n → ℝ := fun k r c ↦ alg.Q k r c
  have hlamMax_nn : 0 ≤ alg.lamMax := le_trans alg.hlamMin_pos.le alg.hlam_le
  have hQ_bdd : Bornology.IsBounded (Set.range qSeq) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨alg.lamMax, ?_⟩; rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hlamMax_nn).mpr fun r ↦
      (pi_norm_le_iff_of_nonneg hlamMax_nn).mpr fun c ↦ by
        simpa [qSeq, Real.norm_eq_abs] using abs_entry_le_of_isHermitian_eigenvalues
          (alg.hQ_herm k) alg.hlamMin_pos (alg.hQ_eig k) r c
  obtain ⟨⟨⟨xStar, xTildeStar⟩, qStar⟩, _, τ, hτ, htup_lim⟩ :=
    tendsto_subseq_of_bounded ((hx_succ_bdd.prod hx).prod hQ_bdd)
      (x := fun j ↦ ((iter.x (φ₀ j + 1), iter.x (φ₀ j)), qSeq (φ₀ j)))
      fun j ↦ ⟨⟨⟨φ₀ j, rfl⟩, ⟨φ₀ j, rfl⟩⟩, ⟨φ₀ j, rfl⟩⟩
  let ψ : ℕ → ℕ := fun j ↦ φ₀ (τ j)
  have hψ : StrictMono ψ := hφ₀_mono.comp hτ
  have hxx_lim := (continuous_fst.tendsto _).comp htup_lim
  have hx_succ_ψ : Tendsto (fun j ↦ iter.x (ψ j + 1)) atTop (𝓝 xStar) :=
    (continuous_fst.tendsto _).comp hxx_lim
  have hx_ψ : Tendsto (fun j ↦ iter.x (ψ j)) atTop (𝓝 xTildeStar) :=
    (continuous_snd.tendsto _).comp hxx_lim
  have hq_lim : Tendsto (fun j ↦ qSeq (ψ j)) atTop (𝓝 qStar) :=
    (continuous_snd.tendsto _).comp htup_lim
  let QStar : Matrix (Fin n) (Fin n) ℝ := Matrix.of qStar
  have hQ_ψ : Tendsto (fun j ↦ alg.Q (ψ j)) atTop (𝓝 QStar) :=
    tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun c ↦
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hq_lim r) c
  have hxTilde_C : xTildeStar ∈ P.C := P.hC_closed.mem_of_tendsto hx_ψ (by
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hψ_pos : 1 ≤ ψ j := le_trans hj (hψ.id_le j)
    rw [(Nat.sub_add_cancel hψ_pos).symm]; exact iter.hx_mem (ψ j - 1))
  choose tSeq ωSeq ht_mem hω_mem hn_mem using iter.exists_subgradients_subproblem
  have hs_bdd := DCProblem.isBounded_subgradients_of_isBounded hx P.hh iter.hs_mem
  have ht_bdd := DCProblem.isBounded_subgradients_of_isBounded hx_succ_bdd P.hg ht_mem
  have hinv_σ : Tendsto (fun j ↦ (iter.sigma (ψ j))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hσ.comp hψ.tendsto_atTop)
  have hratio : Tendsto (fun j ↦ iter.rho (ψ j) / iter.sigma (ψ j)) atTop (𝓝 0) :=
    (iter.tendsto_rho_div_sigma_zero hσ).comp hψ.tendsto_atTop
  have hts0 : Tendsto (fun j ↦ (iter.sigma (ψ j))⁻¹ • (tSeq (ψ j) - iter.s (ψ j)))
      atTop (𝓝 0) := by
    have h1 := (tendsto_smul_comp_zero_of_isBounded ψ hinv_σ ht_bdd).sub
      (tendsto_smul_comp_zero_of_isBounded ψ hinv_σ hs_bdd)
    rw [sub_zero] at h1; exact h1.congr fun _ ↦ (smul_sub _ _ _).symm
  have hmu0 : Tendsto (fun j ↦ (iter.sigma (ψ j))⁻¹ • P.eqMatTransposeVec (iter.mu (ψ j + 1)))
      atTop (𝓝 0) := by
    have hm := (tendsto_smul_comp_zero_of_isBounded ψ hinv_σ iter.isBounded_range_v).add
      (tendsto_smul_comp_zero_of_isBounded (fun j ↦ ψ j + 1) hratio
        (isBounded_range_comp_continuous hx P.continuous_eqMap))
    rw [add_zero] at hm
    have hm' : Tendsto (fun j ↦ (iter.sigma (ψ j))⁻¹ • iter.mu (ψ j + 1)) atTop (𝓝 0) :=
      hm.congr fun j ↦ by rw [iter.hmu_succ (ψ j), smul_add, smul_smul, div_eq_inv_mul]
    have hAt := (P.continuous_eqMatTransposeVec.tendsto 0).comp hm'
    rw [P.eqMatTransposeVec_zero] at hAt
    exact hAt.congr fun _ ↦ P.eqMatTransposeVec_smul _ _
  have hlam0 : Tendsto
      (fun j ↦ ∑ i : Fin m, ((iter.sigma (ψ j))⁻¹ * iter.lam (ψ j + 1) i) • ωSeq (ψ j) i)
      atTop (𝓝 0) := by
    have hi0 : ∀ i : Fin m,
        Tendsto (fun j ↦ ((iter.sigma (ψ j))⁻¹ * iter.lam (ψ j + 1) i) • ωSeq (ψ j) i)
          atTop (𝓝 0) := fun i ↦ by
      have hωi := DCProblem.isBounded_subgradients_of_isBounded hx_succ_bdd (P.hc i)
        fun k ↦ hω_mem k i
      have hui := isBounded_range_comp_continuous iter.isBounded_range_u
        (PiLp.continuous_apply 2 _ i)
      have hci := isBounded_range_comp_continuous hx (P.continuous_c i)
      have hin := (tendsto_smul_comp_zero_of_isBounded ψ hinv_σ hui).add
        (tendsto_smul_comp_zero_of_isBounded (fun j ↦ ψ j + 1) hratio hci)
      rw [add_zero] at hin
      have hc0 : Tendsto (fun j ↦ (iter.sigma (ψ j))⁻¹ * iter.lam (ψ j + 1) i) atTop (𝓝 0) := by
        have hm := tendsto_max_zero hin; rw [max_self] at hm
        exact hm.congr fun j ↦ by
          dsimp only [ smul_eq_mul]
          rw [iter.scaled_lam_eq_max (inv_nonneg.mpr (iter.sigma_pos (ψ j)).le) (ψ j) i,
            div_eq_inv_mul]
      exact tendsto_smul_comp_zero_of_isBounded ψ hc0 hωi
    simpa using tendsto_finset_sum_nhds Finset.univ fun i _ ↦ hi0 i
  have hprox_lim : Tendsto (fun j ↦ (iter.sigma (ψ j))⁻¹ •
      (iter.sigma (ψ j) • matMulVec (alg.Q (ψ j)) (iter.x (ψ j + 1) - iter.x (ψ j))))
      atTop (𝓝 (matMulVec QStar (xStar - xTildeStar))) :=
    (((continuous_matMulVec_uncurry.tendsto (QStar, xStar - xTildeStar)).comp
      (hQ_ψ.prodMk_nhds (hx_succ_ψ.sub hx_ψ)))).congr fun j ↦
      (inv_smul_smul₀ (iter.sigma_pos (ψ j)).ne' _).symm
  obtain ⟨_, hnStar⟩ := iter.mem_normalCone_of_scaled_subproblem hn_mem ψ
    (fun j ↦ inv_nonneg.mpr (iter.sigma_pos (ψ j)).le) hx_succ_ψ hts0 hmu0 hlam0 hprox_lim
  simp only [zero_add, ← matMulVec_neg, neg_sub] at hnStar
  have hcone_le : ⟪matMulVec QStar (xTildeStar - xStar), xTildeStar - xStar⟫_ℝ ≤ 0 :=
    (Optimization.mem_normalCone_iff.mp hnStar).2 xTildeStar hxTilde_C
  have hqf_le : quadForm QStar (xStar - xTildeStar) ≤ 0 := by
    rw [quadForm_def, show xStar - xTildeStar = -(xTildeStar - xStar) by abel, matMulVec_neg,
      inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]
    exact hcone_le
  have hlb_lim : alg.lamMin * ‖xStar - xTildeStar‖ ^ 2 ≤ quadForm QStar (xStar - xTildeStar) :=
    le_of_tendsto_of_tendsto (((hx_succ_ψ.sub hx_ψ).norm.pow 2).const_mul alg.lamMin)
      ((continuous_quadForm_uncurry.tendsto (QStar, xStar - xTildeStar)).comp
        (hQ_ψ.prodMk_nhds (hx_succ_ψ.sub hx_ψ)))
      (Filter.Eventually.of_forall fun j ↦
        lamMin_mul_norm_sq_le_quadForm (alg.hQ_herm (ψ j)) (alg.hQ_eig (ψ j)) _)
  have hnorm_zero : ‖xStar - xTildeStar‖ = 0 := by
    have hsq_le : ‖xStar - xTildeStar‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (hlb_lim.trans hqf_le) alg.hlamMin_pos
    nlinarith [norm_nonneg (xStar - xTildeStar)]
  have hε_le : ε ≤ ‖xStar - xTildeStar‖ :=
    ge_of_tendsto' (hx_succ_ψ.sub hx_ψ).norm fun j ↦ hφ₀_ge (τ j)
  linarith

private lemma eventually_lam_eq_zero_of_notMem_activeSet (iter : PsALMDCIterates P alg)
    (hρ : Tendsto iter.rho atTop atTop) {Λ : ℕ → ℕ} (hΛ : StrictMono Λ)
    {xHat : EuclideanSpace ℝ (Fin n)}
    (hx_succ : Tendsto (fun j ↦ iter.x (Λ j + 1)) atTop (𝓝 xHat))
    (hxHat : xHat ∈ P.feasibleSet) :
    ∀ᶠ j in atTop, ∀ i : Fin m, i ∉ P.activeSet xHat → iter.lam (Λ j + 1) i = 0 := by
  rw [Filter.eventually_all]; intro i
  by_cases hi : i ∈ P.activeSet xHat
  · exact Filter.Eventually.of_forall fun _ hni ↦ (hni hi).elim
  · have hc_neg : P.c i xHat < 0 := lt_of_le_of_ne
      (((P.mem_feasibleSet_iff xHat).mp hxHat).2.1 i) (by rwa [P.mem_activeSet_iff] at hi)
    have hinv_ρ : Tendsto (fun j ↦ (iter.rho (Λ j))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hρ.comp hΛ.tendsto_atTop)
    have hu_div0 : Tendsto (fun j ↦ (iter.rho (Λ j))⁻¹ * iter.u (Λ j) i) atTop (𝓝 0) := by
      simpa [smul_eq_mul] using tendsto_smul_comp_zero_of_isBounded Λ hinv_ρ
        (isBounded_range_comp_continuous iter.isBounded_range_u (PiLp.continuous_apply 2 _ i))
    have hsum_lim : Tendsto
        (fun j ↦ (iter.rho (Λ j))⁻¹ * iter.u (Λ j) i + P.c i (iter.x (Λ j + 1)))
        atTop (𝓝 (P.c i xHat)) := by
      simpa using hu_div0.add (((P.continuous_c i).tendsto xHat).comp hx_succ)
    filter_upwards [hsum_lim.eventually (Iio_mem_nhds hc_neg)] with j hj_neg _
    change (iter.rho (Λ j))⁻¹ * iter.u (Λ j) i + P.c i (iter.x (Λ j + 1)) < 0 at hj_neg
    have hρ_pos : 0 < iter.rho (Λ j) := iter.rho_pos (Λ j)
    have hmul_neg : iter.u (Λ j) i + iter.rho (Λ j) * P.c i (iter.x (Λ j + 1)) < 0 := by
      have hm := mul_lt_mul_of_pos_left hj_neg hρ_pos
      rwa [mul_zero, mul_add, ← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul] at hm
    rw [iter.hlam_succ (Λ j), vecPosPart_apply, PiLp.add_apply, PiLp.smul_apply,
      P.ineqVec_apply, smul_eq_mul]
    exact max_eq_left hmul_neg.le

/-- Unbounded-parameter global convergence: when `{x^k}` is bounded, `P.feasibleSet` is
nonempty, and `σ_k → ∞`, `{x^k}` admits a feasible accumulation point `x*`, and whenever
`P.MSCQ` holds, `x*` admits multipliers `(λ*, μ*)` forming a generalized KKT triple
`(x*, λ*, μ*)` attained as the limit of `(x^{φ(j)}, λ^{φ(j)}, μ^{φ(j)})` along a strictly
increasing subsequence `φ`. -/
theorem convergence_unbounded (iter : PsALMDCIterates P alg)
    (hx : Bornology.IsBounded (Set.range iter.x))
    (hfeas : P.feasibleSet.Nonempty)
    (hσ : Tendsto iter.sigma atTop atTop) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop iter.x ∧
      xStar ∈ P.feasibleSet ∧
      (P.MSCQ →
        ∃ (lamStar : EuclideanSpace ℝ (Fin m)) (muStar : EuclideanSpace ℝ (Fin p)),
          P.IsGeneralizedKKT xStar lamStar muStar ∧
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            Tendsto (fun j ↦ (iter.x (φ j), iter.lam (φ j), iter.mu (φ j)))
              atTop (𝓝 (xStar, lamStar, muStar))) := by
  have hstep := iter.tendsto_norm_x_sub_zero_of_tendsto_sigma_atTop hx hσ
  have hρ : Tendsto iter.rho atTop atTop :=
    iter.tendsto_rho_atTop_iff_tendsto_sigma_atTop.mpr hσ
  obtain ⟨Λ₀, hΛ₀, hprox_Λ₀⟩ := iter.exists_subseq_tendsto_sigma_smul_matMulVec_zero hx hσ hstep
  choose tSeq ωSeq ht_mem hω_mem hn_mem using iter.exists_subgradients_subproblem
  have hx_succ_bdd : Bornology.IsBounded (Set.range fun k ↦ iter.x (k + 1)) :=
    hx.subset (by rintro _ ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩)
  have hω_bdd : Bornology.IsBounded (Set.range ωSeq) := isBounded_range_fin_pi fun i ↦
    DCProblem.isBounded_subgradients_of_isBounded hx_succ_bdd (P.hc i) fun k ↦ hω_mem k i
  obtain ⟨⟨xHat, ωHat⟩, _, τ₁, hτ₁, hxω_lim⟩ :=
    tendsto_subseq_of_bounded (hx_succ_bdd.prod hω_bdd)
      (x := fun j ↦ (iter.x (Λ₀ j + 1), ωSeq (Λ₀ j))) fun j ↦ ⟨⟨Λ₀ j, rfl⟩, ⟨Λ₀ j, rfl⟩⟩
  let Λ : ℕ → ℕ := fun j ↦ Λ₀ (τ₁ j)
  have hΛ : StrictMono Λ := hΛ₀.comp hτ₁
  have hx_Λ_succ : Tendsto (fun j ↦ iter.x (Λ j + 1)) atTop (𝓝 xHat) :=
    (continuous_fst.tendsto _).comp hxω_lim
  have hω_Λ : ∀ i, Tendsto (fun j ↦ ωSeq (Λ j) i) atTop (𝓝 (ωHat i)) := fun i ↦
    (((continuous_apply i).comp continuous_snd).tendsto _).comp hxω_lim
  have hx_Λ : Tendsto (fun j ↦ iter.x (Λ j)) atTop (𝓝 xHat) := by
    have hsub := hx_Λ_succ.sub
      (tendsto_zero_iff_norm_tendsto_zero.mpr (hstep.comp hΛ.tendsto_atTop))
    rw [sub_zero] at hsub
    exact hsub.congr fun j ↦ sub_sub_cancel (iter.x (Λ j + 1)) (iter.x (Λ j))
  have hxHat_cluster := mapClusterPt_of_strictMono_tendsto hΛ hx_Λ
  have hωHat : ∀ i, ωHat i ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (P.c i z : EReal)) xHat := fun i ↦
    DCProblem.mem_subdifferential_of_tendsto (P.hc i) hx_Λ_succ (hω_Λ i) fun j ↦ hω_mem (Λ j) i
  have hprox_Λ : Tendsto (fun j ↦
      iter.sigma (Λ j) • matMulVec (alg.Q (Λ j)) (iter.x (Λ j + 1) - iter.x (Λ j)))
      atTop (𝓝 0) := hprox_Λ₀.comp hτ₁.tendsto_atTop
  have ht_bdd := DCProblem.isBounded_subgradients_of_isBounded hx_succ_bdd P.hg ht_mem
  have hs_bdd := DCProblem.isBounded_subgradients_of_isBounded hx P.hh iter.hs_mem
  have hinv_ρ_Λ : Tendsto (fun j ↦ (iter.rho (Λ j))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hρ.comp hΛ.tendsto_atTop)
  have hxHat_feas : xHat ∈ P.feasibleSet := by
    have hts_ρ0 : Tendsto (fun j ↦ (iter.rho (Λ j))⁻¹ • (tSeq (Λ j) - iter.s (Λ j)))
        atTop (𝓝 0) := by
      have h1 := (tendsto_smul_comp_zero_of_isBounded Λ hinv_ρ_Λ ht_bdd).sub
        (tendsto_smul_comp_zero_of_isBounded Λ hinv_ρ_Λ hs_bdd)
      rw [sub_zero] at h1; exact h1.congr fun _ ↦ (smul_sub _ _ _).symm
    have hmu_ρ : Tendsto (fun j ↦ (iter.rho (Λ j))⁻¹ • P.eqMatTransposeVec (iter.mu (Λ j + 1)))
        atTop (𝓝 (P.eqMatTransposeVec (P.eqMap xHat))) := by
      have hsum := (tendsto_smul_comp_zero_of_isBounded Λ hinv_ρ_Λ iter.isBounded_range_v).add
        ((P.continuous_eqMap.tendsto xHat).comp hx_Λ_succ)
      rw [zero_add] at hsum
      have hm1 : Tendsto (fun j ↦ (iter.rho (Λ j))⁻¹ • iter.mu (Λ j + 1))
          atTop (𝓝 (P.eqMap xHat)) := hsum.congr fun j ↦ by
        dsimp only [Function.comp_apply]
        rw [iter.hmu_succ (Λ j), smul_add, inv_smul_smul₀ (iter.rho_pos (Λ j)).ne']
      exact ((P.continuous_eqMatTransposeVec.tendsto _).comp hm1).congr fun _ ↦
        P.eqMatTransposeVec_smul _ _
    have hlam_ρ : ∀ i : Fin m, Tendsto (fun j ↦ (iter.rho (Λ j))⁻¹ * iter.lam (Λ j + 1) i)
        atTop (𝓝 (max 0 (P.c i xHat))) := fun i ↦ by
      have hu0 : Tendsto (fun j ↦ (iter.rho (Λ j))⁻¹ * iter.u (Λ j) i) atTop (𝓝 0) := by
        simpa [smul_eq_mul] using tendsto_smul_comp_zero_of_isBounded Λ hinv_ρ_Λ
          (isBounded_range_comp_continuous iter.isBounded_range_u (PiLp.continuous_apply 2 _ i))
      have hin := hu0.add (((P.continuous_c i).tendsto xHat).comp hx_Λ_succ); rw [zero_add] at hin
      refine (tendsto_max_zero hin).congr fun j ↦ ?_
      dsimp only [Function.comp_apply]
      have hpos := iter.rho_pos (Λ j)
      rw [iter.scaled_lam_eq_max (inv_nonneg.mpr hpos.le) (Λ j) i, inv_mul_cancel₀ hpos.ne',
        one_mul]
    have hsum_ρ := tendsto_finset_sum_nhds Finset.univ fun i _ ↦ (hlam_ρ i).smul (hω_Λ i)
    have hprox_ρ0 : Tendsto (fun j ↦ (iter.rho (Λ j))⁻¹ •
        (iter.sigma (Λ j) • matMulVec (alg.Q (Λ j)) (iter.x (Λ j + 1) - iter.x (Λ j))))
        atTop (𝓝 0) := by simpa using hinv_ρ_Λ.smul hprox_Λ
    obtain ⟨hxHat_C, hnHat⟩ := iter.mem_normalCone_of_scaled_subproblem hn_mem Λ
      (fun j ↦ inv_nonneg.mpr (iter.rho_pos (Λ j)).le) hx_Λ_succ hts_ρ0 hmu_ρ hsum_ρ hprox_ρ0
    simp only [zero_add, add_zero] at hnHat
    have hzero_subdiff : (0 : EuclideanSpace ℝ (Fin n)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (P.feasibilityPenalty z : EReal) + Optimization.erealIndicator P.C z) xHat := by
      rw [P.subdifferential_feasibilityPenalty_add_indicator xHat]
      rw [show (0 : EuclideanSpace ℝ (Fin n)) =
          (P.eqMatTransposeVec (P.eqMap xHat) + ∑ i : Fin m, max 0 (P.c i xHat) • ωHat i) +
            (-(P.eqMatTransposeVec (P.eqMap xHat) +
              ∑ i : Fin m, max 0 (P.c i xHat) • ωHat i)) by abel]
      exact Set.add_mem_add (Set.add_mem_add (Set.mem_singleton _)
        (sum_smul_mem_sum_smul_set (fun i ↦ max 0 (P.c i xHat)) ωHat _ hωHat)) hnHat
    have hmin : IsMinOn P.feasibilityPenalty P.C xHat :=
      (Optimization.isMinOn_iff_zero_mem_subdifferential_add_erealIndicator hxHat_C).mpr
        hzero_subdiff
    obtain ⟨zFeas, hzFeas⟩ := hfeas
    have hzFeas_C : zFeas ∈ P.C := ((P.mem_feasibleSet_iff zFeas).mp hzFeas).1
    have hpen_z0 : P.feasibilityPenalty zFeas = 0 :=
      (P.feasibilityPenalty_eq_zero_iff_mem_feasibleSet hzFeas_C).mpr hzFeas
    exact (P.feasibilityPenalty_eq_zero_iff_mem_feasibleSet hxHat_C).mp
      (le_antisymm (hpen_z0 ▸ hmin hzFeas_C) (P.feasibilityPenalty_nonneg xHat))
  refine ⟨xHat, hxHat_cluster, hxHat_feas, fun hmscq ↦ ?_⟩
  have hinact := iter.eventually_lam_eq_zero_of_notMem_activeSet hρ hΛ hx_Λ_succ hxHat_feas
  have hmult_bdd :
      Bornology.IsBounded (Set.range fun j ↦ (iter.lam (Λ j + 1), iter.mu (Λ j + 1))) := by
    by_contra hunbdd
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp hinact
    have hex_large : ∀ (N : ℕ) (B : ℝ),
        ∃ j ≥ N, B < ‖iter.lam (Λ j + 1)‖ + ‖iter.mu (Λ j + 1)‖ := by
      by_contra hnot; push Not at hnot; obtain ⟨N, B, hNB⟩ := hnot; apply hunbdd
      rw [Metric.isBounded_iff_subset_closedBall 0]
      let Sfin : ℝ := ∑ j ∈ Finset.range N, ‖(iter.lam (Λ j + 1), iter.mu (Λ j + 1))‖
      refine ⟨max B 0 + Sfin, ?_⟩; rintro _ ⟨j, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hj : N ≤ j
      · have hsum_le := hNB j hj
        have hl : ‖iter.lam (Λ j + 1)‖ ≤ max B 0 :=
          (by linarith [norm_nonneg (iter.mu (Λ j + 1))] : ‖iter.lam (Λ j + 1)‖ ≤ B).trans
            (le_max_left B 0)
        have hm : ‖iter.mu (Λ j + 1)‖ ≤ max B 0 :=
          (by linarith [norm_nonneg (iter.lam (Λ j + 1))] : ‖iter.mu (Λ j + 1)‖ ≤ B).trans
            (le_max_left B 0)
        have hS_nn : 0 ≤ Sfin := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        exact (max_le hl hm).trans (by linarith)
      · have hle_S : ‖(iter.lam (Λ j + 1), iter.mu (Λ j + 1))‖ ≤ Sfin :=
          Finset.single_le_sum (f := fun t ↦ ‖(iter.lam (Λ t + 1), iter.mu (Λ t + 1))‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (not_le.mp hj))
        linarith [le_max_right B 0]
    obtain ⟨ν, hν_mono, hν_ge_J₀, hr_gt⟩ := exists_strictMono_ge_and_gt J₀ hex_large
    let r : ℕ → ℝ := fun k ↦ ‖iter.lam (Λ (ν k) + 1)‖ + ‖iter.mu (Λ (ν k) + 1)‖
    have hr_pos : ∀ k, 0 < r k := fun k ↦
      lt_trans (by positivity : (0 : ℝ) < (k : ℝ) + 1) (hr_gt k)
    have hr_top : Tendsto r atTop atTop := tendsto_atTop_mono (fun k ↦ (hr_gt k).le)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hinv_r : Tendsto (fun k ↦ (r k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr_top
    let lamN : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ (r k)⁻¹ • iter.lam (Λ (ν k) + 1)
    let muN : ℕ → EuclideanSpace ℝ (Fin p) := fun k ↦ (r k)⁻¹ • iter.mu (Λ (ν k) + 1)
    have hnorm_sum_one : ∀ k, ‖lamN k‖ + ‖muN k‖ = 1 := fun k ↦ by
      have hpos := hr_pos k
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), ← mul_add]
      exact inv_mul_cancel₀ hpos.ne'
    have hN_bdd : Bornology.IsBounded (Set.range fun k ↦ (lamN k, muN k)) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨1, ?_⟩; rintro _ ⟨k, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]; have h1 := hnorm_sum_one k
      exact max_le (by linarith [norm_nonneg (muN k)]) (by linarith [norm_nonneg (lamN k)])
    obtain ⟨⟨lamTilde, muTilde⟩, _, τ, hτ, hN_lim⟩ :=
      tendsto_subseq_of_bounded hN_bdd fun k ↦ ⟨k, rfl⟩
    have hlamN_lim : Tendsto (fun k ↦ lamN (τ k)) atTop (𝓝 lamTilde) :=
      (continuous_fst.tendsto _).comp hN_lim
    have hmuN_lim : Tendsto (fun k ↦ muN (τ k)) atTop (𝓝 muTilde) :=
      (continuous_snd.tendsto _).comp hN_lim
    have hnorm_tilde : ‖lamTilde‖ + ‖muTilde‖ = 1 :=
      tendsto_nhds_unique (hlamN_lim.norm.add hmuN_lim.norm)
        (tendsto_const_nhds.congr fun k ↦ (hnorm_sum_one (τ k)).symm)
    have hne_zero : lamTilde ≠ 0 ∨ muTilde ≠ 0 := by
      by_contra hboth; push Not at hboth; simp [hboth.1, hboth.2] at hnorm_tilde
    have hlamTilde_nn : ∀ i, 0 ≤ lamTilde i := fun i ↦
      ge_of_tendsto' (((PiLp.continuous_apply 2 _ i).tendsto lamTilde).comp hlamN_lim) fun k ↦
        mul_nonneg (inv_nonneg.mpr (hr_pos (τ k)).le) (iter.lam_nonneg (Λ (ν (τ k))) i)
    have hlamTilde_inact : ∀ i, i ∉ P.activeSet xHat → lamTilde i = 0 := fun i hi ↦
      tendsto_nhds_unique (((PiLp.continuous_apply 2 _ i).tendsto lamTilde).comp hlamN_lim)
        (tendsto_const_nhds.congr fun k ↦ by
          dsimp only [lamN, Function.comp_apply]
          rw [PiLp.smul_apply, smul_eq_mul, hJ₀ (ν (τ k)) (hν_ge_J₀ (τ k)) i hi, mul_zero])
    have hinner_zero : ⟪lamTilde, P.ineqVec xHat⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, P.ineqVec_apply]
      by_cases hi : i ∈ P.activeSet xHat
      · rw [(P.mem_activeSet_iff xHat i).mp hi, zero_mul]
      · rw [hlamTilde_inact i hi, mul_zero]
    let ξ : ℕ → ℕ := fun k ↦ Λ (ν (τ k))
    have hξ_sub : StrictMono (fun k ↦ ν (τ k)) := hν_mono.comp hτ
    have hinv_r_τ : Tendsto (fun k ↦ (r (τ k))⁻¹) atTop (𝓝 0) := hinv_r.comp hτ.tendsto_atTop
    have hts_zero : Tendsto (fun k ↦ (r (τ k))⁻¹ • (tSeq (ξ k) - iter.s (ξ k))) atTop (𝓝 0) := by
      have h1 := (tendsto_smul_comp_zero_of_isBounded ξ hinv_r_τ ht_bdd).sub
        (tendsto_smul_comp_zero_of_isBounded ξ hinv_r_τ hs_bdd)
      rw [sub_zero] at h1; exact h1.congr fun _ ↦ (smul_sub _ _ _).symm
    have hmu_lim' : Tendsto (fun k ↦ (r (τ k))⁻¹ • P.eqMatTransposeVec (iter.mu (ξ k + 1)))
        atTop (𝓝 (P.eqMatTransposeVec muTilde)) :=
      ((P.continuous_eqMatTransposeVec.tendsto muTilde).comp hmuN_lim).congr fun k ↦ by
        dsimp only [muN, ξ, Function.comp_apply]; exact P.eqMatTransposeVec_smul _ _
    have hsum_lim : Tendsto
        (fun k ↦ ∑ i : Fin m, ((r (τ k))⁻¹ * iter.lam (ξ k + 1) i) • ωSeq (ξ k) i)
        atTop (𝓝 (∑ i : Fin m, lamTilde i • ωHat i)) :=
      tendsto_finset_sum_nhds Finset.univ fun i _ ↦
        ((((PiLp.continuous_apply 2 _ i).tendsto lamTilde).comp hlamN_lim).smul
          ((hω_Λ i).comp hξ_sub.tendsto_atTop) : _)
    have hprox_zero : Tendsto (fun k ↦ (r (τ k))⁻¹ •
        (iter.sigma (ξ k) • matMulVec (alg.Q (ξ k)) (iter.x (ξ k + 1) - iter.x (ξ k))))
        atTop (𝓝 0) := by simpa using hinv_r_τ.smul (hprox_Λ.comp hξ_sub.tendsto_atTop)
    obtain ⟨_, hnHat⟩ := iter.mem_normalCone_of_scaled_subproblem hn_mem ξ
      (fun k ↦ inv_nonneg.mpr (hr_pos (τ k)).le) (hx_Λ_succ.comp hξ_sub.tendsto_atTop)
      hts_zero hmu_lim' hsum_lim hprox_zero
    simp only [zero_add, add_zero] at hnHat
    have hzero_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈
        {P.eqMatTransposeVec muTilde} +
          (∑ i : Fin m, lamTilde i •
            TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
              (fun z ↦ (P.c i z : EReal)) xHat) +
          Optimization.normalCone P.C xHat := by
      rw [show (0 : EuclideanSpace ℝ (Fin n)) =
          (P.eqMatTransposeVec muTilde + ∑ i : Fin m, lamTilde i • ωHat i) +
            (-(P.eqMatTransposeVec muTilde + ∑ i : Fin m, lamTilde i • ωHat i)) by abel]
      exact Set.add_mem_add
        (Set.add_mem_add (Set.mem_singleton _) (sum_smul_mem_sum_smul_set lamTilde ωHat _ hωHat))
        hnHat
    exact (P.nnamcq_def xHat).mp (hmscq.nnamcq hxHat_feas)
      ⟨lamTilde, muTilde, hne_zero, hlamTilde_nn, hzero_mem, hinner_zero⟩
  have ht_Λ_bdd : Bornology.IsBounded (Set.range fun j ↦ tSeq (Λ j)) :=
    ht_bdd.subset (by rintro _ ⟨j, rfl⟩; exact ⟨Λ j, rfl⟩)
  have hs_Λ_bdd : Bornology.IsBounded (Set.range fun j ↦ iter.s (Λ j)) :=
    hs_bdd.subset (by rintro _ ⟨j, rfl⟩; exact ⟨Λ j, rfl⟩)
  obtain ⟨⟨⟨lamStar, muStar⟩, ⟨tStar, sStar⟩⟩, _, τ₂, hτ₂, hall_lim⟩ :=
    tendsto_subseq_of_bounded (hmult_bdd.prod (ht_Λ_bdd.prod hs_Λ_bdd))
      (x := fun j ↦ ((iter.lam (Λ j + 1), iter.mu (Λ j + 1)), (tSeq (Λ j), iter.s (Λ j))))
      fun j ↦ ⟨⟨j, rfl⟩, ⟨⟨j, rfl⟩, ⟨j, rfl⟩⟩⟩
  let ψ : ℕ → ℕ := fun j ↦ Λ (τ₂ j)
  have hψ : StrictMono ψ := hΛ.comp hτ₂
  let φ : ℕ → ℕ := fun j ↦ ψ j + 1
  have hφ : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ hab) 1
  have hlm_lim := (continuous_fst.tendsto _).comp hall_lim
  have hts_lim := (continuous_snd.tendsto _).comp hall_lim
  have hlam_lim : Tendsto (fun j ↦ iter.lam (φ j)) atTop (𝓝 lamStar) :=
    (continuous_fst.tendsto _).comp hlm_lim
  have hmu_lim : Tendsto (fun j ↦ iter.mu (φ j)) atTop (𝓝 muStar) :=
    (continuous_snd.tendsto _).comp hlm_lim
  have ht_lim : Tendsto (fun j ↦ tSeq (ψ j)) atTop (𝓝 tStar) :=
    (continuous_fst.tendsto _).comp hts_lim
  have hs_lim : Tendsto (fun j ↦ iter.s (ψ j)) atTop (𝓝 sStar) :=
    (continuous_snd.tendsto _).comp hts_lim
  have hx_φ : Tendsto (fun j ↦ iter.x (φ j)) atTop (𝓝 xHat) := hx_Λ_succ.comp hτ₂.tendsto_atTop
  have hx_ψ : Tendsto (fun j ↦ iter.x (ψ j)) atTop (𝓝 xHat) := hx_Λ.comp hτ₂.tendsto_atTop
  refine ⟨lamStar, muStar, ?_, φ, hφ, hx_φ.prodMk_nhds (hlam_lim.prodMk_nhds hmu_lim)⟩
  have htStar := DCProblem.mem_subdifferential_of_tendsto P.hg hx_φ ht_lim fun j ↦ ht_mem (ψ j)
  have hsStar :=
    DCProblem.mem_subdifferential_of_tendsto P.hh hx_ψ hs_lim fun j ↦ iter.hs_mem (ψ j)
  have hmu_At : Tendsto (fun j ↦ (1 : ℝ) • P.eqMatTransposeVec (iter.mu (ψ j + 1)))
      atTop (𝓝 (P.eqMatTransposeVec muStar)) :=
    ((P.continuous_eqMatTransposeVec.tendsto muStar).comp hmu_lim).congr fun j ↦ (one_smul _ _).symm
  have hsum_φ : Tendsto (fun j ↦ ∑ i : Fin m, ((1 : ℝ) * iter.lam (ψ j + 1) i) • ωSeq (ψ j) i)
      atTop (𝓝 (∑ i : Fin m, lamStar i • ωHat i)) :=
    (tendsto_finset_sum_nhds Finset.univ fun i _ ↦
      (((PiLp.continuous_apply 2 _ i).tendsto lamStar).comp hlam_lim).smul
        ((hω_Λ i).comp hτ₂.tendsto_atTop)).congr fun j ↦
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [Function.comp_apply, φ]; rw [one_mul]
  obtain ⟨_, hnStar⟩ := iter.mem_normalCone_of_scaled_subproblem hn_mem ψ
    (fun _ ↦ zero_le_one) hx_φ
    ((ht_lim.sub hs_lim).congr fun _ ↦ (one_smul _ _).symm) hmu_At hsum_φ
    ((hprox_Λ.comp hτ₂.tendsto_atTop).congr fun _ ↦ (one_smul _ _).symm)
  obtain ⟨hxHat_C, hc_le, heq0⟩ := (P.mem_feasibleSet_iff xHat).mp hxHat_feas
  rw [P.isGeneralizedKKT_def]
  refine ⟨⟨sStar, hsStar, ?_⟩, fun i ↦ ⟨hc_le i, ?_, ?_⟩, (P.eqMap_eq_zero_iff xHat).mp heq0,
    hxHat_C⟩
  · rw [show sStar = ((tStar + P.eqMatTransposeVec muStar) + ∑ i : Fin m, lamStar i • ωHat i) +
        (-(tStar - sStar + P.eqMatTransposeVec muStar +
          (∑ i : Fin m, lamStar i • ωHat i) + 0)) by abel]
    exact Set.add_mem_add
      (Set.add_mem_add (Set.add_mem_add htStar (Set.mem_singleton _))
        (sum_smul_mem_sum_smul_set lamStar ωHat _ hωHat)) hnStar
  · exact ge_of_tendsto' (((PiLp.continuous_apply 2 _ i).tendsto lamStar).comp hlam_lim)
      fun j ↦ iter.lam_nonneg (ψ j) i
  · by_cases hi : i ∈ P.activeSet xHat
    · rw [(P.mem_activeSet_iff xHat i).mp hi, mul_zero]
    · have hlam_i0 : lamStar i = 0 :=
        tendsto_nhds_unique (((PiLp.continuous_apply 2 _ i).tendsto lamStar).comp hlam_lim)
          (tendsto_const_nhds.congr' (by
            filter_upwards [hτ₂.tendsto_atTop.eventually hinact] with j hj
            exact (hj i hi).symm))
      rw [hlam_i0, zero_mul]

/-- Unconditional feasible cluster-point corollary in the unbounded proximal-parameter regime:
when `{x^k}` is bounded, `P.feasibleSet` is nonempty, and `σ_k → ∞`, `{x^k}` admits at least one
feasible accumulation point. -/
theorem exists_feasible_clusterPt_of_tendsto_sigma_atTop (iter : PsALMDCIterates P alg)
    (hx : Bornology.IsBounded (Set.range iter.x))
    (hfeas : P.feasibleSet.Nonempty)
    (hσ : Tendsto iter.sigma atTop atTop) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop iter.x ∧ xStar ∈ P.feasibleSet := by
  obtain ⟨xStar, hcl, hfeasStar, _⟩ := iter.convergence_unbounded hx hfeas hσ
  exact ⟨xStar, hcl, hfeasStar⟩

/-- Equivalent unbounded-penalty formulation: when `{x^k}` is bounded, `P.feasibleSet` is
nonempty, and `ρ_k → ∞`, `{x^k}` admits a feasible accumulation point `x*` that satisfies the
generalized KKT conditions along a primal-dual subsequence whenever `P.MSCQ` holds. -/
theorem convergence_unbounded_of_tendsto_rho (iter : PsALMDCIterates P alg)
    (hx : Bornology.IsBounded (Set.range iter.x))
    (hfeas : P.feasibleSet.Nonempty)
    (hρ : Tendsto iter.rho atTop atTop) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop iter.x ∧
      xStar ∈ P.feasibleSet ∧
      (P.MSCQ →
        ∃ (lamStar : EuclideanSpace ℝ (Fin m)) (muStar : EuclideanSpace ℝ (Fin p)),
          P.IsGeneralizedKKT xStar lamStar muStar ∧
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            Tendsto (fun j ↦ (iter.x (φ j), iter.lam (φ j), iter.mu (φ j)))
              atTop (𝓝 (xStar, lamStar, muStar))) :=
  iter.convergence_unbounded hx hfeas (iter.tendsto_rho_atTop_iff_tendsto_sigma_atTop.mp hρ)

/-- Unbounded-parameter primal-dual generalized KKT convergence under `P.MSCQ`. -/
theorem convergence_unbounded_of_mscq (iter : PsALMDCIterates P alg)
    (hx : Bornology.IsBounded (Set.range iter.x))
    (hmscq : P.MSCQ)
    (hσ : Tendsto iter.sigma atTop atTop) :
    ∃ (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m))
      (muStar : EuclideanSpace ℝ (Fin p)),
      MapClusterPt xStar atTop iter.x ∧
      P.IsGeneralizedKKT xStar lamStar muStar ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ (iter.x (φ j), iter.lam (φ j), iter.mu (φ j)))
          atTop (𝓝 (xStar, lamStar, muStar)) := by
  obtain ⟨xTilde, hs⟩ := P.mscq_iff.mp hmscq
  obtain ⟨xStar, hcl, _, hkkt⟩ := iter.convergence_unbounded hx ⟨xTilde, hs.mem_feasibleSet⟩ hσ
  obtain ⟨lamStar, muStar, hgen, hsub⟩ := hkkt hmscq
  exact ⟨xStar, lamStar, muStar, hcl, hgen, hsub⟩

/-- Combined global convergence theorem in both parameter regimes: assuming `{x^k}` is bounded
and `P.feasibleSet` is nonempty,
1. `{σ_k}` is bounded above if and only if `{ρ_k}` is bounded above, and in this case every
   accumulation point `x*` of `{x^k}` yields a generalized KKT triple `(x*, λ*, μ*)` attained
   along a strictly increasing primal-dual subsequence;
2. `σ_k → ∞` if and only if `ρ_k → ∞`, and in this case `{x^k}` admits a feasible accumulation
   point `x*` which, under `P.MSCQ`, yields a generalized KKT triple `(x*, λ*, μ*)` attained
   along a strictly increasing primal-dual subsequence. -/
theorem main_convergence (iter : PsALMDCIterates P alg)
    (hx : Bornology.IsBounded (Set.range iter.x))
    (hfeas : P.feasibleSet.Nonempty) :
    (BddAbove (Set.range iter.sigma) ↔ BddAbove (Set.range iter.rho)) ∧
    ((BddAbove (Set.range iter.sigma) ∨ BddAbove (Set.range iter.rho)) →
      ∀ xStar : EuclideanSpace ℝ (Fin n), MapClusterPt xStar atTop iter.x →
        ∃ (lamStar : EuclideanSpace ℝ (Fin m)) (muStar : EuclideanSpace ℝ (Fin p)),
          P.IsGeneralizedKKT xStar lamStar muStar ∧
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            Tendsto (fun j ↦ (iter.x (φ j), iter.lam (φ j), iter.mu (φ j)))
              atTop (𝓝 (xStar, lamStar, muStar))) ∧
    (Tendsto iter.sigma atTop atTop ↔ Tendsto iter.rho atTop atTop) ∧
    ((Tendsto iter.sigma atTop atTop ∨ Tendsto iter.rho atTop atTop) →
      ∃ xStar : EuclideanSpace ℝ (Fin n),
        MapClusterPt xStar atTop iter.x ∧
        xStar ∈ P.feasibleSet ∧
        (P.MSCQ →
          ∃ (lamStar : EuclideanSpace ℝ (Fin m)) (muStar : EuclideanSpace ℝ (Fin p)),
            P.IsGeneralizedKKT xStar lamStar muStar ∧
            ∃ φ : ℕ → ℕ, StrictMono φ ∧
              Tendsto (fun j ↦ (iter.x (φ j), iter.lam (φ j), iter.mu (φ j)))
                atTop (𝓝 (xStar, lamStar, muStar)))) := by
  refine ⟨iter.bddAbove_range_rho_iff_bddAbove_range_sigma.symm, ?_,
    iter.tendsto_rho_atTop_iff_tendsto_sigma_atTop.symm, ?_⟩
  · rintro (hσ | hρ) xStar hxStar
    · exact iter.convergence_bounded hx hσ hxStar
    · exact iter.convergence_bounded_of_bddAbove_rho hx hρ hxStar
  · rintro (hσ | hρ)
    · exact iter.convergence_unbounded hx hfeas hσ
    · exact iter.convergence_unbounded_of_tendsto_rho hx hfeas hρ

/-- Exhaustive dichotomy corollary: whenever `{x^k}` is bounded and `P.MSCQ` holds, `{x^k}`
admits an accumulation point `x*` together with multipliers `(λ*, μ*)` such that `(x*, λ*, μ*)`
is a generalized KKT point of `P` and `(x^{φ(j)}, λ^{φ(j)}, μ^{φ(j)}) → (x*, λ*, μ*)` along a
strictly increasing subsequence `φ` (regardless of whether `{σ_k}` stays bounded or diverges). -/
theorem exists_generalizedKKT_subseq_of_mscq (iter : PsALMDCIterates P alg)
    (hx : Bornology.IsBounded (Set.range iter.x))
    (hmscq : P.MSCQ) :
    ∃ (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m))
      (muStar : EuclideanSpace ℝ (Fin p)),
      MapClusterPt xStar atTop iter.x ∧
      P.IsGeneralizedKKT xStar lamStar muStar ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ (iter.x (φ j), iter.lam (φ j), iter.mu (φ j)))
          atTop (𝓝 (xStar, lamStar, muStar)) := by
  by_cases hσ : BddAbove (Set.range iter.sigma)
  · obtain ⟨xStar, _, φ₀, hφ₀, hx_φ₀⟩ := tendsto_subseq_of_bounded hx fun k ↦ ⟨k, rfl⟩
    have hxStar := mapClusterPt_of_strictMono_tendsto hφ₀ hx_φ₀
    obtain ⟨lamStar, muStar, hkkt, hsub⟩ := iter.convergence_bounded hx hσ hxStar
    exact ⟨xStar, lamStar, muStar, hxStar, hkkt, hsub⟩
  · exact iter.convergence_unbounded_of_mscq hx hmscq
      (iter.tendsto_sigma_atTop_iff_not_bddAbove.mpr hσ)

/-- Compact-constraint corollary: when `P.C` is compact and `P.MSCQ` holds, boundedness of
`{x^k}` is automatic and every trajectory admits a primal-dual subsequence converging to a
generalized KKT point of `P`. -/
theorem exists_generalizedKKT_subseq_of_isCompact_of_mscq (iter : PsALMDCIterates P alg)
    (hC : IsCompact P.C)
    (hmscq : P.MSCQ) :
    ∃ (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m))
      (muStar : EuclideanSpace ℝ (Fin p)),
      MapClusterPt xStar atTop iter.x ∧
      P.IsGeneralizedKKT xStar lamStar muStar ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ (iter.x (φ j), iter.lam (φ j), iter.mu (φ j)))
          atTop (𝓝 (xStar, lamStar, muStar)) :=
  iter.exists_generalizedKKT_subseq_of_mscq (iter.isBounded_range_x_of_isCompact hC) hmscq

end PsALMDCIterates

/-! ### Concrete Nonsmooth Nonconvex Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness on `ℝ²` (`n = 2`, `m = 2`, `p = 1`): a concrete nonsmooth,
genuinely nonconvex DC problem (`g(x) = ‖x‖`, `h(x) = |x₀|`, `x₀ + x₁ = 0`, `‖x‖² - 1 ≤ 0`,
`x₀ - 1/2 ≤ 0`, `C = [-2, 2]²`) and non-scalar SPD proximal configuration (`Q_k = diag(1, 2)`)
simultaneously satisfying `IsCompact P.C`, `P.MSCQ`, `P.StCQ`, `P.feasibleSet.Nonempty`,
`¬ ConvexOn ℝ P.C P.obj`, `¬ ConvexOn ℝ Set.univ P.obj`, and admitting an infinite iterate
trajectory with a primal-dual subsequence converging to a generalized KKT point. -/
theorem nonvacuity_witness_dcProblem_2_2_1 :
    ∃ (P : DCProblem 2 2 1) (alg : PsALMDC 2 2 1),
      IsCompact P.C ∧ P.MSCQ ∧ P.StCQ ∧ P.feasibleSet.Nonempty ∧
      ¬ ConvexOn ℝ P.C P.obj ∧ ¬ ConvexOn ℝ Set.univ P.obj ∧
      ∃ (iter : PsALMDCIterates P alg) (xStar : EuclideanSpace ℝ (Fin 2))
        (lamStar : EuclideanSpace ℝ (Fin 2)) (muStar : EuclideanSpace ℝ (Fin 1)),
        MapClusterPt xStar atTop iter.x ∧
        P.IsGeneralizedKKT xStar lamStar muStar ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun j ↦ (iter.x (φ j), iter.lam (φ j), iter.mu (φ j)))
            atTop (𝓝 (xStar, lamStar, muStar)) := by
  have hg_conv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ (norm_add_le _ _).trans_eq (by
      simp only [smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb])⟩
  have hh_conv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])⟩
  have hc0_conv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 - 1) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq (by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb])
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq; nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
  have hc1_conv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - (1 / 2 : ℝ)) :=
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ hab ↦ by simp [smul_eq_mul]; linarith⟩
  let boxC : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 2 ∧ |x 1| ≤ 2}
  have hC_closed : IsClosed boxC :=
    (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)
  have hC_conv : Convex ℝ boxC := fun x hx y hy a b ha hb hab ↦ by
    have hcoord : ∀ i : Fin 2, |x i| ≤ 2 → |y i| ≤ 2 → |a * x i + b * y i| ≤ 2 :=
      fun i hxi hyi ↦ by
        have htri := (abs_add_le (a * x i) (b * y i)).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
        nlinarith
    exact ⟨hcoord 0 hx.1 hy.1, hcoord 1 hx.2 hy.2⟩
  let P : DCProblem 2 2 1 :=
    { g := fun x ↦ ‖x‖, hg := hg_conv, h := fun x ↦ |x 0|, hh := hh_conv
      A := Matrix.of ![![1, 1]], b := 0
      c := ![fun x ↦ ‖x‖ ^ 2 - 1, fun x ↦ x 0 - (1 / 2 : ℝ)]
      hc := fun i ↦ by fin_cases i; exacts [hc0_conv, hc1_conv]
      C := boxC, hC_nonempty := ⟨0, by simp [boxC]⟩
      hC_closed := hC_closed, hC_convex := hC_conv }
  have hC_comp : IsCompact P.C := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3).of_isClosed_subset
      P.hC_closed fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 8 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      nlinarith [abs_le.mp hx.1, abs_le.mp hx.2]
    nlinarith [norm_nonneg x]
  have hmscq : P.MSCQ := by
    rw [P.mscq_iff]; refine ⟨0, P.isSlaterPoint_iff 0 |>.mpr ?_⟩
    refine ⟨by simp [P, boxC], fun i ↦ by fin_cases i <;> norm_num [P], by simp [P], ?_⟩
    have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 ⊆ P.eqMap '' P.C := by
      intro y hy; rw [Metric.mem_ball, dist_zero_right] at hy
      have hy_sq : (y 0) ^ 2 ≤ 4 := by
        have h1 : ‖y‖ ^ 2 = (y 0) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
        nlinarith [norm_nonneg y]
      have hy_abs : |y 0| ≤ 2 := by nlinarith [sq_abs (y 0), abs_nonneg (y 0)]
      refine ⟨WithLp.toLp 2 ![y 0, 0], ⟨by simpa using hy_abs, by norm_num⟩, ?_⟩
      ext j; fin_cases j
      simp [P, DCProblem.eqMap_apply, DCProblem.eqMatVec_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    exact interior_maximal hball_sub Metric.isOpen_ball (Metric.mem_ball_self zero_lt_two)
  have hnot_conv_C : ¬ ConvexOn ℝ P.C P.obj := by
    intro hconv
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    let xₘ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = xₘ := by
      ext i; fin_cases i <;> simp [x₁, x₂, xₘ]; norm_num
    have hineq := hconv.2 (by simp [P, boxC, x₁] : x₁ ∈ P.C) (by simp [P, boxC, x₂] : x₂ ∈ P.C)
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid] at hineq; simp only [smul_eq_mul, DCProblem.obj_apply] at hineq
    have hx₁_lt : ‖x₁‖ < 3 / 2 := by
      have hsq : ‖x₁‖ ^ 2 = 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x₁]
      nlinarith [norm_nonneg x₁]
    have hx₂_lt : ‖x₂‖ < 3 / 2 := by
      have hsq : ‖x₂‖ ^ 2 = 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x₂]
      nlinarith [norm_nonneg x₂]
    have hxₘ_eq : ‖xₘ‖ = 1 := by
      have hsq : ‖xₘ‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [xₘ]
      nlinarith [norm_nonneg xₘ]
    have hh₁ : P.h x₁ = 1 := by simp [P, x₁]
    have hh₂ : P.h x₂ = 1 := by simp [P, x₂]
    have hhₘ : P.h xₘ = 0 := by simp [P, xₘ]
    change ‖xₘ‖ - P.h xₘ ≤ 1 / 2 * (‖x₁‖ - P.h x₁) + 1 / 2 * (‖x₂‖ - P.h x₂) at hineq
    linarith
  have hnot_conv_univ : ¬ ConvexOn ℝ Set.univ P.obj := fun hconv ↦
    hnot_conv_C (hconv.subset (subset_univ P.C) P.hC_convex)
  let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
  have hQ₀ : Q₀.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q₀]
  have hQ₀_eig : ∀ i : Fin 2, 1 ≤ hQ₀.eigenvalues i ∧ hQ₀.eigenvalues i ≤ 2 := fun i ↦ by
    let b := hQ₀.eigenvectorBasis i
    have hb_norm : (b 0) ^ 2 + (b 1) ^ 2 = 1 := by
      have hn := congrArg (· ^ 2) (hQ₀.eigenvectorBasis.orthonormal.1 i)
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hn; simpa [b] using hn
    have hmul := hQ₀.mulVec_eigenvectorBasis i
    have h0 : b 0 = hQ₀.eigenvalues i * b 0 := by
      simpa [Q₀, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hmul 0
    have h1 : 2 * b 1 = hQ₀.eigenvalues i * b 1 := by
      simpa [Q₀, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hmul 1
    have hsum : (b 0) ^ 2 + 2 * (b 1) ^ 2 = hQ₀.eigenvalues i := by
      calc (b 0) ^ 2 + 2 * (b 1) ^ 2 = (b 0) * b 0 + (2 * b 1) * b 1 := by ring
        _ = (hQ₀.eigenvalues i * b 0) * b 0 + (hQ₀.eigenvalues i * b 1) * b 1 := by
          rw [← h0, ← h1]
        _ = hQ₀.eigenvalues i * ((b 0) ^ 2 + (b 1) ^ 2) := by ring
        _ = hQ₀.eigenvalues i := by rw [hb_norm, mul_one]
    exact ⟨by nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)],
      by nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)]⟩
  let alg : PsALMDC 2 2 1 :=
    { Q := fun _ ↦ Q₀, hQ_herm := fun _ ↦ hQ₀, lamMin := 1, lamMax := 2
      hlamMin_pos := zero_lt_one, hlam_le := by norm_num, hQ_eig := fun _ ↦ hQ₀_eig
      x0 := WithLp.toLp 2 ![1, -1], v0 := 0, u0 := 0, hu0_nonneg := fun _ ↦ by simp
      sigma0 := 1, eps0 := 1, hsigma0_pos := zero_lt_one, heps0_pos := zero_lt_one
      M := 2, N := 1, hN_pos := zero_lt_one, hNM := by omega
      α := 1 / 2, β := 1 / 2, γ := 1 / 2, θ := 1 / 2
      hα := ⟨by norm_num, by norm_num⟩, hβ := ⟨by norm_num, by norm_num⟩
      hγ := ⟨by norm_num, by norm_num⟩, hθ := ⟨by norm_num, by norm_num⟩
      etaBar := 2, hetaBar := by norm_num }
  obtain ⟨iter⟩ := PsALMDC.exists_iterates P alg
  obtain ⟨xStar, lamStar, muStar, hcl, hkkt, hsub⟩ :=
    iter.exists_generalizedKKT_subseq_of_isCompact_of_mscq hC_comp hmscq
  obtain ⟨xTilde, hs⟩ := P.mscq_iff.mp hmscq
  exact ⟨P, alg, hC_comp, hmscq, hmscq.stCQ, ⟨xTilde, hs.mem_feasibleSet⟩,
    hnot_conv_C, hnot_conv_univ, iter, xStar, lamStar, muStar, hcl, hkkt, hsub⟩

end Papers.arxiv_2505_15369

end
