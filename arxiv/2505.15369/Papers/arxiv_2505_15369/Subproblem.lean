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

public import PaperLib.Optimization.VariationalAnalysis.ScalarChainRule
public import Papers.arxiv_2505_15369.ProximalGrowth

import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
import PaperLib.Optimization.VariationalAnalysis.MoreauRockafellar
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Subproblem Optimality, Trajectory Existence, Stopping Criterion, and Bounded-Parameter Convergence

Subproblem strong convexity and unique solvability, exact subdifferential optimality conditions,
existence of infinite algorithm trajectories, generalized KKT stationarity at finite termination,
subgradient boundedness and closed-graph helpers, and convergence in the bounded proximal-parameter
regime for Kanzow and Neder, *An adaptive proximal safeguarded augmented Lagrangian method for
nonsmooth DC problems with convex constraints* (`arXiv:2505.15369v4`, JNSAO Vol. 6, 2026, DOI:
`10.46298/jnsao-2026-15731`), proved under standard Lean axioms inside
`namespace Papers.arxiv_2505_15369`.

## Main declarations

* `DCProblem.linAugLag_eq_sum_shiftedPosPartSq`, `DCProblem.convexOn_linAugLag`,
  `DCProblem.strongConvexOn_subproblemObj`, `DCProblem.existsUnique_subproblem_minimizer` —
  convexity, strong convexity, and unique solvability of each proximal subproblem.
* `DCProblem.subproblem_optimality_without_prox`, `PsALMDCIterates.subproblem_optimality`,
  `PsALMDCIterates.exists_subgradients_subproblem` — exact subdifferential optimality conditions.
* `PsALMDC.exists_iterates` — existence of infinite algorithmic trajectories.
* `PsALMDCIterates.StopsAt.isGeneralizedKKT` — finite termination yields a generalized KKT triple.
* `DCProblem.isBounded_subgradients_of_isBounded`, `DCProblem.mem_subdifferential_of_tendsto`,
  `DCProblem.mem_normalCone_C_of_tendsto` — subgradient boundedness and closedness helpers.
* `PsALMDCIterates.convergence_bounded`, `PsALMDCIterates.convergence_bounded_of_bddAbove_rho` —
  primal-dual generalized KKT convergence in the bounded-`σ_k` (or bounded-`ρ_k`) regime.

## Source correspondence

Anchored to `psALMDC_jnsao.tex` (`arXiv:2505.15369v4`):
* Subproblem and optimality (`\label{alg: subprob}`, `\eqref{eq: optCond_subprobWithoutProx}`,
  `\eqref{eq: optCond_subprob}`, `\eqref{eq: optCond_Cone}`, lines 378–386, 439–455, 815–828).
* Stopping criterion (`\label{alg: termination}`, Lemma 3.2, lines 386, 488–497).
* Bounded-parameter convergence (`\label{thm: convergence_bounded}`, lines 785, 790–841).

## Formalization Notes

None in this module.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2505_15369

/-! ### Private Convex-Analytical and Smooth-Gradient Helpers -/

private lemma convexOn_and_hasGradientAt_of_quad_remainder {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {rem : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdecomp : ∀ x y, ψ y - ψ x - ⟪grad x, y - x⟫_ℝ = rem (y - x))
    (hrem_nn : ∀ d, 0 ≤ rem d) (hrem_ub : ∃ C ≥ 0, ∀ d, rem d ≤ C * ‖d‖ ^ 2) :
    ConvexOn ℝ Set.univ ψ ∧ ∀ x, HasGradientAt ψ (grad x) x := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, ?_⟩
  · simp only [smul_eq_mul]
    set w := a • x + b • y
    have hx : 0 ≤ ψ x - ψ w - ⟪grad w, x - w⟫_ℝ := (hdecomp w x).symm ▸ hrem_nn (x - w)
    have hy : 0 ≤ ψ y - ψ w - ⟪grad w, y - w⟫_ℝ := (hdecomp w y).symm ▸ hrem_nn (y - w)
    have hcomb : a • (x - w) + b • (y - w) = 0 := by
      calc a • (x - w) + b • (y - w) = (a • x + b • y) - (a + b) • w := by
            rw [smul_sub, smul_sub, add_smul]; abel
        _ = w - (1 : ℝ) • w := by rw [hab]
        _ = 0 := by rw [one_smul, sub_self]
    have hinner0 : a * ⟪grad w, x - w⟫_ℝ + b * ⟪grad w, y - w⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
        inner_zero_right]
    have hsum_nn := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have hpw : a * ψ w + b * ψ w = ψ w := by rw [← add_mul, hab, one_mul]
    linarith
  · obtain ⟨C, _, hC⟩ := hrem_ub
    intro x; rw [hasGradientAt_iff_tendsto]
    have hbound : ∀ y, ‖y - x‖⁻¹ * ‖ψ y - ψ x - ⟪grad x, y - x⟫_ℝ‖ ≤ C * ‖y - x‖ := fun y ↦ by
      rw [hdecomp x y, Real.norm_of_nonneg (hrem_nn (y - x))]
      rcases eq_or_ne ‖y - x‖ 0 with h0 | hne
      · rw [h0, inv_zero, zero_mul, mul_zero]
      · exact (mul_le_mul_of_nonneg_left (hC (y - x))
          (inv_nonneg.mpr (norm_nonneg _))).trans_eq (by field_simp [hne])
    have hrhs : Tendsto (fun y ↦ C * ‖y - x‖) (𝓝 x) (𝓝 0) :=
      (show C * ‖x - x‖ = 0 by simp) ▸
        (((continuous_id.sub continuous_const).norm).const_mul C).tendsto x
    exact squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
      hbound hrhs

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
  have heq : (fun z ↦ ((f₁ z + f₂ z : ℝ) : EReal)) =
      (fun z ↦ (f₁ z : EReal)) + (fun z ↦ (f₂ z : EReal)) :=
    funext fun z ↦ EReal.coe_add (f₁ z) (f₂ z)
  rw [heq]
  exact VariationalAnalysis.subdifferential_add_eq_of_continuousAt
    (VariationalAnalysis.isProperConvex_coe_of_convexOn hf₁)
    (VariationalAnalysis.isProperConvex_coe_of_convexOn hf₂)
    ⟨EReal.coe_ne_top _, EReal.coe_ne_top _⟩ hcont₂ x

private lemma mem_finset_sum_set_iff {E ι : Type*} [AddCommMonoid E]
    (I : Finset ι) (S : ι → Set E) (y : E) :
    y ∈ ∑ i ∈ I, S i ↔ ∃ f : ι → E, (∀ i ∈ I, f i ∈ S i) ∧ ∑ i ∈ I, f i = y := by
  classical
  induction I using Finset.induction_on generalizing y with
  | empty =>
    simp only [Finset.sum_empty, Set.mem_zero, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and]
    exact ⟨fun hy ↦ ⟨fun _ ↦ y, hy.symm⟩, fun ⟨_, hf⟩ ↦ hf.symm⟩
  | @insert a K ha ih =>
    rw [Finset.sum_insert ha, Set.mem_add]
    refine ⟨?_, fun ⟨f, hf_mem, hf_sum⟩ ↦ ⟨f a, hf_mem a (Finset.mem_insert_self a K),
      ∑ i ∈ K, f i, (ih _).mpr ⟨f, fun i hi ↦ hf_mem i (Finset.mem_insert_of_mem hi), rfl⟩,
      (Finset.sum_insert ha).symm.trans hf_sum⟩⟩
    rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨g, hg_mem, rfl⟩ := (ih v).mp hv
    refine ⟨fun i ↦ if i = a then u else g i, fun i hi ↦ ?_, ?_⟩
    · dsimp only; split_ifs with hia
      · exact hia ▸ hu
      · exact hg_mem i ((Finset.mem_insert.mp hi).resolve_left hia)
    · rw [Finset.sum_insert ha]; simp only [↓reduceIte]
      exact congrArg (u + ·) (Finset.sum_congr rfl fun i hiK ↦
        ite_eq_right_iff.mpr fun hia ↦ (ha (hia ▸ hiK)).elim)

private lemma convexOn_and_hasGradientAt_half_quadForm {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin)
    (hEig : ∀ i, lamMin ≤ hQ.eigenvalues i ∧ hQ.eigenvalues i ≤ lamMax)
    {σ : ℝ} (hσ : 0 < σ) (xk : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun z ↦ (σ / 2) * quadForm Q (z - xk)) ∧
      ∀ x, HasGradientAt (fun z ↦ (σ / 2) * quadForm Q (z - xk)) (σ • matMulVec Q (x - xk)) x := by
  refine convexOn_and_hasGradientAt_of_quad_remainder
    (rem := fun d ↦ (σ / 2) * quadForm Q d) ?_ ?_ ?_
  · intro x y
    have hy : y - xk = (x - xk) + (y - x) := by abel
    have hqf : quadForm Q ((x - xk) + (y - x)) =
        quadForm Q (x - xk) + 2 * ⟪matMulVec Q (x - xk), y - x⟫_ℝ + quadForm Q (y - x) := by
      rw [quadForm_def, quadForm_def, quadForm_def, matMulVec_add, inner_add_left,
        inner_add_right, inner_add_right, inner_matMulVec_symm hQ (x - xk) (y - x),
        real_inner_comm (y - x) (matMulVec Q (x - xk))]; ring
    rw [hy, hqf, real_inner_smul_left]; ring
  · exact fun d ↦ mul_nonneg (half_pos hσ).le
      (le_trans (mul_nonneg hlamMin.le (sq_nonneg _)) (lamMin_mul_norm_sq_le_quadForm hQ hEig d))
  · refine ⟨(σ / 2) * ‖matMulVecCLM Q‖, by positivity, fun d ↦ ?_⟩
    have hub : quadForm Q d ≤ ‖matMulVecCLM Q‖ * ‖d‖ ^ 2 := by
      rw [quadForm_def, ← matMulVecCLM_apply]
      exact (real_inner_le_norm d _).trans
        ((mul_le_mul_of_nonneg_left ((matMulVecCLM Q).le_opNorm d) (norm_nonneg d)).trans_eq
          (by ring))
    exact (mul_le_mul_of_nonneg_left hub (half_pos hσ).le).trans_eq (by ring)

/-! ### Subproblem Convexity, Strong Convexity, Unique Minimizer, and Subgradient Calculus -/

namespace DCProblem

variable {n m p : ℕ} (P : DCProblem n m p)

/-- Componentwise scalar-penalty expansion of the linearized safeguarded augmented Lagrangian. -/
lemma linAugLag_eq_sum_shiftedPosPartSq (ρ : ℝ) (xk sk z : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin p)) :
    P.linAugLag ρ xk sk z u v =
      P.g z - P.h xk - ⟪sk, z - xk⟫_ℝ + ⟪v, P.eqMap z⟫_ℝ + (ρ / 2) * ‖P.eqMap z‖ ^ 2 +
        (∑ i : Fin m, VariationalAnalysis.shiftedPosPartSq ρ (u i) (P.c i z)) -
        (1 / (2 * ρ)) * ‖u‖ ^ 2 := by
  rw [P.linAugLag_def, norm_vecPosPart_sq]
  have hsum : (1 / (2 * ρ)) * ∑ i : Fin m, (max 0 ((u + ρ • P.ineqVec z) i)) ^ 2 =
      ∑ i : Fin m, VariationalAnalysis.shiftedPosPartSq ρ (u i) (P.c i z) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [VariationalAnalysis.shiftedPosPartSq_apply]
  linarith

private noncomputable def linAugLagSmoothPart (ρ : ℝ) (xk sk : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -P.h xk - ⟪sk, z - xk⟫_ℝ + ⟪v, P.eqMap z⟫_ℝ + (ρ / 2) * ‖P.eqMap z‖ ^ 2 -
    (1 / (2 * ρ)) * ‖u‖ ^ 2

private lemma convexOn_and_hasGradientAt_linAugLagSmoothPart {ρ : ℝ} (hρ : 0 < ρ)
    (xk sk : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin p)) :
    ConvexOn ℝ Set.univ (P.linAugLagSmoothPart ρ xk sk u v) ∧
      ∀ x, HasGradientAt (P.linAugLagSmoothPart ρ xk sk u v)
        (-sk + P.eqMatTransposeVec (v + ρ • P.eqMap x)) x := by
  refine convexOn_and_hasGradientAt_of_quad_remainder
    (rem := fun d ↦ (ρ / 2) * ‖P.eqMatVec d‖ ^ 2) ?_
    (fun _ ↦ mul_nonneg (half_pos hρ).le (sq_nonneg _)) ?_
  · intro x y
    set d := y - x
    have hy_xk : y - xk = (x - xk) + d := by dsimp only [d]; abel
    have heq_y : P.eqMap y = P.eqMap x + P.eqMatVec d := by rw [← P.eqMap_sub_eqMap y x]; abel
    have hgrad_inner : ⟪-sk + P.eqMatTransposeVec (v + ρ • P.eqMap x), d⟫_ℝ =
        -⟪sk, d⟫_ℝ + ⟪v, P.eqMatVec d⟫_ℝ + ρ * ⟪P.eqMap x, P.eqMatVec d⟫_ℝ := by
      rw [P.eqMatTransposeVec_add, P.eqMatTransposeVec_smul, inner_add_left, inner_add_left,
        inner_neg_left, real_inner_smul_left, P.inner_eqMatTransposeVec, P.inner_eqMatTransposeVec]
      ring
    dsimp only [linAugLagSmoothPart]
    change _ - _ - ⟪-sk + P.eqMatTransposeVec (v + ρ • P.eqMap x), d⟫_ℝ = _
    rw [hy_xk, inner_add_right, heq_y, inner_add_right, norm_add_sq_real, hgrad_inner]; ring
  · let L := (Matrix.toEuclideanLin P.A).toContinuousLinearMap
    refine ⟨(ρ / 2) * ‖L‖ ^ 2, by positivity, fun d ↦ ?_⟩
    have hnorm_le : ‖P.eqMatVec d‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖d‖ ^ 2 := by
      rw [P.eqMatVec_def d, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm d) 2
    exact (mul_le_mul_of_nonneg_left hnorm_le (half_pos hρ).le).trans_eq (by ring)

private lemma convexOn_sum_shiftedPosPartSq {ρ : ℝ} (hρ : 0 < ρ)
    (u : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ
      (fun z ↦ ∑ i : Fin m, VariationalAnalysis.shiftedPosPartSq ρ (u i) (P.c i z)) := by
  simpa only [one_mul] using
    Optimization.convexOn_finset_sum_mul (C := Set.univ) convex_univ Finset.univ
      (p := fun _ : Fin m ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
      (f := fun i z ↦ VariationalAnalysis.shiftedPosPartSq ρ (u i) (P.c i z))
      (fun i _ ↦ VariationalAnalysis.convexOn_shiftedPosPartSq_comp hρ (u i) (P.hc i))

/-- For `ρ > 0`, the linearized safeguarded augmented Lagrangian `z ↦ P.linAugLag ρ xk sk z u v` is
globally convex on `Set.univ`. -/
theorem convexOn_linAugLag {ρ : ℝ} (hρ : 0 < ρ) (xk sk : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin p)) :
    ConvexOn ℝ Set.univ (fun z ↦ P.linAugLag ρ xk sk z u v) := by
  have heq : (fun z ↦ P.linAugLag ρ xk sk z u v) = fun z ↦
      (P.g z + P.linAugLagSmoothPart ρ xk sk u v z) +
        ∑ i : Fin m, VariationalAnalysis.shiftedPosPartSq ρ (u i) (P.c i z) :=
    funext fun z ↦ by rw [P.linAugLag_eq_sum_shiftedPosPartSq, linAugLagSmoothPart]; ring
  rw [heq]
  exact (P.hg.add (P.convexOn_and_hasGradientAt_linAugLagSmoothPart hρ xk sk u v).1).add
    (P.convexOn_sum_shiftedPosPartSq hρ u)

/-- Adding the symmetric positive-definite proximal penalty `(σ / 2) * quadForm (alg.Q k) (z - xk)`
(`ρ > 0`, `σ > 0`) renders the subproblem objective `(σ * alg.lamMin)`-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_subproblemObj (alg : PsALMDC n m p) (k : ℕ)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (xk sk : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin p)) :
    StrongConvexOn Set.univ (σ * alg.lamMin)
      (fun z ↦ P.linAugLag ρ xk sk z u v + (σ / 2) * quadForm (alg.Q k) (z - xk)) := by
  have hsymm : ∀ w₁ w₂, ⟪w₁, matMulVecCLM (alg.Q k) w₂⟫_ℝ = ⟪matMulVecCLM (alg.Q k) w₁, w₂⟫_ℝ :=
    fun w₁ w₂ ↦ by simp [inner_matMulVec_symm (alg.hQ_herm k) w₁ w₂]
  have hpd : ∀ w, alg.lamMin * ‖w‖ ^ 2 ≤ ⟪w, matMulVecCLM (alg.Q k) w⟫_ℝ := fun w ↦ by
    rw [matMulVecCLM_apply, ← quadForm_def]
    exact lamMin_mul_norm_sq_le_quadForm (alg.hQ_herm k) (alg.hQ_eig k) w
  have hsc := VariationalAnalysis.strongConvexOn_add_half_quad
    (P.convexOn_linAugLag hρ xk sk u v) hsymm hpd hσ xk
  have heq : (fun z ↦ P.linAugLag ρ xk sk z u v +
        (σ / 2) * ⟪z - xk, matMulVecCLM (alg.Q k) (z - xk)⟫_ℝ) =
      fun z ↦ P.linAugLag ρ xk sk z u v + (σ / 2) * quadForm (alg.Q k) (z - xk) :=
    funext fun _ ↦ by rw [matMulVecCLM_apply, ← quadForm_def]
  rwa [heq] at hsc

/-- For `ρ > 0` and `σ > 0`, the proximal augmented Lagrangian subproblem admits a unique minimizer
over the nonempty closed convex set `P.C`. -/
theorem existsUnique_subproblem_minimizer (alg : PsALMDC n m p) (k : ℕ)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (xk sk : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin p)) :
    ∃! xNext, xNext ∈ P.C ∧
      IsMinOn (fun z ↦ P.linAugLag ρ xk sk z u v + (σ / 2) * quadForm (alg.Q k) (z - xk))
        P.C xNext :=
  VariationalAnalysis.existsUnique_isMinOn_of_strongConvexOn (mul_pos hσ alg.hlamMin_pos)
    (P.strongConvexOn_subproblemObj alg k hρ hσ xk sk u v) P.hC_nonempty P.hC_closed P.hC_convex

private lemma subdifferential_linAugLag {ρ : ℝ} (hρ : 0 < ρ)
    (xk sk x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin p)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (P.linAugLag ρ xk sk z u v : EReal)) x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (P.g z : EReal)) x +
        {-sk + P.eqMatTransposeVec (v + ρ • P.eqMap x)} +
        (∑ i : Fin m, max 0 (u i + ρ * P.c i x) •
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (P.c i z : EReal)) x) := by
  have hsmooth := P.convexOn_and_hasGradientAt_linAugLagSmoothPart hρ xk sk u v
  have heq : (fun z ↦ (P.linAugLag ρ xk sk z u v : EReal)) = fun z ↦
      (((P.g z + P.linAugLagSmoothPart ρ xk sk u v z) +
          ∑ i : Fin m, VariationalAnalysis.shiftedPosPartSq ρ (u i) (P.c i z) : ℝ) : EReal) :=
    funext fun z ↦ congrArg (fun r : ℝ ↦ (r : EReal))
      (by rw [P.linAugLag_eq_sum_shiftedPosPartSq, linAugLagSmoothPart]; ring)
  rw [heq,
    subdifferential_coe_add (f₁ := fun z ↦ P.g z + P.linAugLagSmoothPart ρ xk sk u v z)
      (P.hg.add hsmooth.1) (P.convexOn_sum_shiftedPosPartSq hρ u) x,
    subdifferential_coe_add P.hg hsmooth.1 x,
    VariationalAnalysis.subdifferential_coe_eq_singleton_of_hasGradientAt hsmooth.1 (hsmooth.2 x)]
  congr 1
  simpa only [one_mul, one_smul,
    VariationalAnalysis.subdifferential_shiftedPosPartSq_comp hρ _ (P.hc _) x] using
    VariationalAnalysis.subdifferential_finset_sum_nonneg_mul (H := EuclideanSpace ℝ (Fin n))
      Finset.univ (φ := fun i z ↦ VariationalAnalysis.shiftedPosPartSq ρ (u i) (P.c i z))
      (fun i _ ↦ VariationalAnalysis.convexOn_shiftedPosPartSq_comp hρ (u i) (P.hc i))
      (lam := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) x

private lemma exists_subgradients_of_mem_subdifferential_linAugLag {ρ : ℝ} (hρ : 0 < ρ)
    {xk sk x w : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin p)}
    (hw : w ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (P.linAugLag ρ xk sk z u v : EReal)) x) :
    ∃ (t : EuclideanSpace ℝ (Fin n)) (ω : Fin m → EuclideanSpace ℝ (Fin n)),
      t ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (P.g z : EReal)) x ∧
      (∀ i, ω i ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (P.c i z : EReal)) x) ∧
      w = t - sk + P.eqMatTransposeVec (v + ρ • P.eqMap x) +
        ∑ i : Fin m, vecPosPart (u + ρ • P.ineqVec x) i • ω i := by
  rw [P.subdifferential_linAugLag hρ xk sk x u v] at hw
  obtain ⟨w₁, hw₁, wSum, hwSum, rfl⟩ := Set.mem_add.mp hw
  obtain ⟨t, ht, wGrad, hwGrad, rfl⟩ := Set.mem_add.mp hw₁
  rw [Set.mem_singleton_iff] at hwGrad; subst hwGrad
  have hwSum' : wSum ∈ ∑ i : Fin m, vecPosPart (u + ρ • P.ineqVec x) i •
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (P.c i z : EReal)) x :=
    by simpa [vecPosPart_apply] using hwSum
  obtain ⟨f, hf_mem, rfl⟩ := (mem_finset_sum_set_iff _ _ _).mp hwSum'
  choose ω hω_mem hω_eq using fun i : Fin m ↦ Set.mem_smul_set.mp (hf_mem i (Finset.mem_univ i))
  refine ⟨t, ω, ht, hω_mem, ?_⟩
  rw [Finset.sum_congr rfl fun i _ ↦ (hω_eq i).symm]; abel

private lemma mem_kkt_rhs_of_neg_mem_normalCone {x s pVec t : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin m)} {mu : EuclideanSpace ℝ (Fin p)}
    {ω : Fin m → EuclideanSpace ℝ (Fin n)}
    (ht : t ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (P.g z : EReal)) x)
    (hω : ∀ i, ω i ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (P.c i z : EReal)) x)
    (hn : -(t - s + P.eqMatTransposeVec mu + (∑ i : Fin m, lam i • ω i) + pVec) ∈
      Optimization.normalCone P.C x) :
    s - pVec ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (P.g z : EReal)) x +
        {P.eqMatTransposeVec mu} +
        (∑ i : Fin m, lam i •
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (P.c i z : EReal)) x) +
        Optimization.normalCone P.C x := by
  have hsum := (mem_finset_sum_set_iff Finset.univ
    (fun i ↦ lam i • TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (P.c i z : EReal)) x) _).mpr
    ⟨fun i ↦ lam i • ω i, fun i _ ↦ Set.smul_mem_smul_set (hω i), rfl⟩
  have heq : s - pVec = ((t + P.eqMatTransposeVec mu) + ∑ i : Fin m, lam i • ω i) +
      (-(t - s + P.eqMatTransposeVec mu + (∑ i : Fin m, lam i • ω i) + pVec)) := by abel
  rw [heq]
  exact Set.add_mem_add (Set.add_mem_add (Set.add_mem_add ht (Set.mem_singleton _)) hsum) hn

/-- First-order optimality condition for minimizing the linearized augmented Lagrangian over `P.C`
without a proximal term. -/
theorem subproblem_optimality_without_prox {ρ : ℝ} (hρ : 0 < ρ)
    {xk sk xNext : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin p)}
    (hx_mem : xNext ∈ P.C)
    (hx_min : IsMinOn (fun z ↦ P.linAugLag ρ xk sk z u v) P.C xNext) :
    sk ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (P.g z : EReal)) xNext +
        {P.eqMatTransposeVec (v + ρ • P.eqMap xNext)} +
        (∑ i : Fin m, vecPosPart (u + ρ • P.ineqVec xNext) i •
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (P.c i z : EReal)) xNext) +
        Optimization.normalCone P.C xNext := by
  obtain ⟨w, hw, nC, hnC, hsum0⟩ := Set.mem_add.mp
    ((Optimization.isMinOn_iff_zero_mem_subdifferential_add_normalCone_of_finiteDimensional
      P.hC_convex (P.convexOn_linAugLag hρ xk sk u v) hx_mem).mp hx_min)
  obtain ⟨t, ω, ht, hω, rfl⟩ := P.exists_subgradients_of_mem_subdifferential_linAugLag hρ hw
  have hnC_eq : nC = -(t - sk + P.eqMatTransposeVec (v + ρ • P.eqMap xNext) +
      (∑ i : Fin m, vecPosPart (u + ρ • P.ineqVec xNext) i • ω i) + 0) := by
    have h1 := congrArg (fun z ↦ nC - z) hsum0; abel_nf at h1 ⊢; exact h1.symm
  rw [hnC_eq] at hnC
  have hres := P.mem_kkt_rhs_of_neg_mem_normalCone ht hω hnC
  rwa [sub_zero] at hres

/-! ### Bounded Subgradients, Subdifferential Closed Graph, and Normal-Cone Robustness -/

/-- For a bounded sequence `{seqX k}` in `ℝⁿ` and a globally convex function `φ : ℝⁿ → ℝ`, any
selected sequence of subgradients `seqG k ∈ ∂φ(seqX k)` is bounded. -/
theorem isBounded_subgradients_of_isBounded {n : ℕ}
    {seqX seqG : ℕ → EuclideanSpace ℝ (Fin n)} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hx : Bornology.IsBounded (Set.range seqX)) (hφ : ConvexOn ℝ Set.univ φ)
    (hmem : ∀ k, seqG k ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (φ z : EReal)) (seqX k)) :
    Bornology.IsBounded (Set.range seqG) := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := closure (Set.range seqX)
  have hK_ne : K.Nonempty := ⟨seqX 0, subset_closure ⟨0, rfl⟩⟩
  have hcomp := (VariationalAnalysis.subgradientImage_nonempty_and_isCompact
    (VariationalAnalysis.isProperConvex_coe_of_convexOn hφ) hK_ne
    hx.isCompact_closure (by simp)).2
  refine hcomp.isBounded.subset fun _ ⟨k, hk⟩ ↦ hk ▸
    (TauCeti.mem_subgradientImage_iff (innerₗ (EuclideanSpace ℝ (Fin n)))).mpr
      ⟨seqX k, subset_closure ⟨k, rfl⟩, hmem k⟩

/-- Sequential closed-graph property of the convex subdifferential for globally convex real-valued
functions on `ℝⁿ`. -/
theorem mem_subdifferential_of_tendsto {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {xSeq gSeq : ℕ → EuclideanSpace ℝ (Fin n)} {x g : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto xSeq atTop (𝓝 x)) (hg : Tendsto gSeq atTop (𝓝 g))
    (hmem : ∀ j, gSeq j ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (φ z : EReal)) (xSeq j)) :
    g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (φ z : EReal)) x :=
  VariationalAnalysis.mem_subdifferential_of_tendsto_seq_lsc
    (VariationalAnalysis.isProperConvex_coe_of_convexOn hφ)
    (continuous_coe_real_ereal.comp
      (continuousOn_univ.mp (hφ.continuousOn isOpen_univ))).lowerSemicontinuous
    hx hg hmem

/-- Sequential outer semicontinuity (robustness) of the normal cone `N_C` of the closed convex set
`P.C`. -/
theorem mem_normalCone_C_of_tendsto {xSeq vSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {x v : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto xSeq atTop (𝓝 x)) (hv : Tendsto vSeq atTop (𝓝 v))
    (hmem : ∀ j, vSeq j ∈ Optimization.normalCone P.C (xSeq j)) :
    x ∈ P.C ∧ v ∈ Optimization.normalCone P.C x := by
  have hx_mem : x ∈ P.C := P.hC_closed.mem_of_tendsto hx
    (Filter.Eventually.of_forall fun j ↦ (Optimization.mem_normalCone_iff.mp (hmem j)).1)
  refine ⟨hx_mem, Optimization.mem_normalCone_iff.mpr ⟨hx_mem, fun y hy ↦ ?_⟩⟩
  exact le_of_tendsto' (hv.inner (tendsto_const_nhds.sub hx)) fun j ↦
    (Optimization.mem_normalCone_iff.mp (hmem j)).2 y hy

end DCProblem

/-! ### Existence of Infinite Algorithm Trajectories -/

namespace PsALMDC

private structure StepState (n m p : ℕ) where
  xk : EuclideanSpace ℝ (Fin n)
  (vk muk : EuclideanSpace ℝ (Fin p))
  (uk lamk uPrev : EuclideanSpace ℝ (Fin m))
  (sigmak rhok epsk rhoPrev : ℝ)
  hsigma_pos : 0 < sigmak
  hrho_pos : 0 < rhok
  (Kk I1k : ℕ)

private lemma subdiffH_nonempty {n m p : ℕ} (P : DCProblem n m p)
    (x : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (P.h z : EReal)) x).Nonempty :=
  (VariationalAnalysis.subdifferential_nonempty_convex_isCompact
    (VariationalAnalysis.isProperConvex_coe_of_convexOn P.hh) (x := x) (by simp)).1

private lemma subprobMin_exists {n m p : ℕ} (P : DCProblem n m p)
    (alg : PsALMDC n m p) (k : ℕ) (st : StepState n m p) :
    ∃ xNext, xNext ∈ P.C ∧
      IsMinOn (fun z ↦ P.linAugLag st.rhok st.xk (subdiffH_nonempty P st.xk).choose z st.uk st.vk +
        (st.sigmak / 2) * quadForm (alg.Q k) (z - st.xk)) P.C xNext :=
  (P.existsUnique_subproblem_minimizer alg k st.hrho_pos st.hsigma_pos st.xk
    (subdiffH_nonempty P st.xk).choose st.uk st.vk).exists

private def stepSuccPred {n m p : ℕ} (P : DCProblem n m p) (alg : PsALMDC n m p)
    (k : ℕ) (st : StepState n m p) : Prop :=
  let xNext := (subprobMin_exists P alg k st).choose
  1 ≤ k ∧ ‖P.eqMap xNext‖ ≤ alg.θ * ‖P.eqMap st.xk‖ ∧
    ‖vecMin (- P.ineqVec xNext) (st.rhok⁻¹ • st.uk)‖ ≤
      alg.θ * ‖vecMin (- P.ineqVec st.xk) (st.rhoPrev⁻¹ • st.uPrev)‖

private lemma unsuccSigma_pos {n m p : ℕ} (alg : PsALMDC n m p)
    (xk xNext : EuclideanSpace ℝ (Fin n)) {sigmak : ℝ} (hsig : 0 < sigmak) (epsk : ℝ) :
    0 < unsuccSigma alg xk xNext sigmak epsk := by
  rw [unsuccSigma_def]; split_ifs
  · exact mul_pos (lt_trans zero_lt_one alg.hetaBar) hsig
  · refine lt_of_lt_of_le ?_ (le_max_right _ _)
    rw [unsuccEta_def]; split_ifs
    · exact mul_pos (lt_trans zero_lt_one alg.hetaBar) hsig
    · simpa using hsig

private noncomputable def nextStepState {n m p : ℕ} (P : DCProblem n m p)
    (alg : PsALMDC n m p) (k : ℕ) (st : StepState n m p) : StepState n m p :=
  let xNext := (subprobMin_exists P alg k st).choose
  let sigUnsucc := unsuccSigma alg st.xk xNext st.sigmak st.epsk
  let K' := unsuccKPre alg ‖xNext - st.xk‖ st.epsk st.Kk
  let I1' := unsuccI1Pre alg st.xk xNext sigUnsucc st.I1k
  let isSucc := stepSuccPred P alg k st
  let dec := Classical.propDecidable isSucc
  let sigmaNext := @ite ℝ isSucc dec st.sigmak sigUnsucc
  have hsigmaNext_pos : 0 < sigmaNext := by
    dsimp only [sigmaNext]; split_ifs
    · exact st.hsigma_pos
    · exact unsuccSigma_pos alg st.xk xNext st.hsigma_pos st.epsk
  let rhoNext := @ite ℝ isSucc dec st.rhok (sigmaNext ^ alg.γ)
  have hrhoNext_pos : 0 < rhoNext := by
    dsimp only [rhoNext]; split_ifs
    · exact st.hrho_pos
    · exact Real.rpow_pos_of_pos hsigmaNext_pos alg.γ
  { xk := xNext, vk := auxUpdateV st.vk (P.eqMap xNext),
    muk := st.vk + st.rhok • P.eqMap xNext, uk := auxUpdateU st.uk (P.ineqVec xNext),
    lamk := vecPosPart (st.uk + st.rhok • P.ineqVec xNext), uPrev := st.uk,
    sigmak := sigmaNext, rhok := rhoNext,
    epsk := @ite ℝ isSucc dec st.epsk
      (if alg.M ≤ K' ∧ alg.N ≤ I1' then alg.β * st.epsk else st.epsk),
    rhoPrev := st.rhok, hsigma_pos := hsigmaNext_pos, hrho_pos := hrhoNext_pos,
    Kk := @ite ℕ isSucc dec st.Kk (if alg.M ≤ K' ∧ alg.N ≤ I1' then 0 else K'),
    I1k := @ite ℕ isSucc dec st.I1k (if alg.M ≤ K' ∧ alg.N ≤ I1' then 0 else I1') }

private noncomputable def trajState {n m p : ℕ} (P : DCProblem n m p)
    (alg : PsALMDC n m p) : ℕ → StepState n m p
  | 0 =>
    { xk := alg.x0, vk := alg.v0, muk := 0, uk := alg.u0, lamk := 0, uPrev := alg.u0,
      sigmak := alg.sigma0, rhok := alg.sigma0 ^ alg.γ, epsk := alg.eps0,
      rhoPrev := alg.sigma0 ^ alg.γ, hsigma_pos := alg.hsigma0_pos,
      hrho_pos := Real.rpow_pos_of_pos alg.hsigma0_pos alg.γ, Kk := 0, I1k := 0 }
  | k + 1 => nextStepState P alg k (trajState P alg k)

/-- Every valid problem instance `P` and algorithmic parameter configuration `alg` generates at
least one infinite iterate trajectory `PsALMDCIterates P alg`. -/
theorem exists_iterates {n m p : ℕ} (P : DCProblem n m p) (alg : PsALMDC n m p) :
    Nonempty (PsALMDCIterates P alg) :=
  ⟨{ x := fun k ↦ (trajState P alg k).xk,
     s := fun k ↦ (subdiffH_nonempty P (trajState P alg k).xk).choose,
     sigma := fun k ↦ (trajState P alg k).sigmak, rho := fun k ↦ (trajState P alg k).rhok,
     eps := fun k ↦ (trajState P alg k).epsk, u := fun k ↦ (trajState P alg k).uk,
     lam := fun k ↦ (trajState P alg k).lamk, v := fun k ↦ (trajState P alg k).vk,
     mu := fun k ↦ (trajState P alg k).muk, K := fun k ↦ (trajState P alg k).Kk,
     I1 := fun k ↦ (trajState P alg k).I1k,
     succStep := fun k ↦ stepSuccPred P alg k (trajState P alg k),
     hx0 := rfl, hv0 := rfl, hu0 := rfl, hsigma0 := rfl, heps0 := rfl, hrho0 := rfl,
     hK0 := rfl, hI10 := rfl,
     hs_mem := fun k ↦ (subdiffH_nonempty P (trajState P alg k).xk).choose_spec,
     hx_mem := fun k ↦ (subprobMin_exists P alg k (trajState P alg k)).choose_spec.1,
     hx_min := fun k ↦ (subprobMin_exists P alg k (trajState P alg k)).choose_spec.2,
     hmu_succ := fun _ ↦ rfl, hlam_succ := fun _ ↦ rfl,
     hsuccStep_iff := fun k hk ↦ by
       obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
       dsimp only [trajState, nextStepState, stepSuccPred]; simp [hk],
     hsigma_succ := fun k hs ↦ by dsimp only [trajState, nextStepState]; simp [hs],
     hrho_succ := fun k hs ↦ by dsimp only [trajState, nextStepState]; simp [hs],
     heps_succ := fun k hs ↦ by dsimp only [trajState, nextStepState]; simp [hs],
     hK_succ := fun k hs ↦ by dsimp only [trajState, nextStepState]; simp [hs],
     hI1_succ := fun k hs ↦ by dsimp only [trajState, nextStepState]; simp [hs],
     hsigma_unsucc := fun k hs ↦ by dsimp only [trajState, nextStepState]; simp [hs],
     hrho_unsucc := fun k hs ↦ by dsimp only [trajState, nextStepState]; simp [hs],
     heps_unsucc := fun k hs ↦ by dsimp only [trajState, nextStepState]; simp [hs],
     hK_unsucc := fun k hs ↦ by dsimp only [trajState, nextStepState]; simp [hs],
     hI1_unsucc := fun k hs ↦ by dsimp only [trajState, nextStepState]; simp [hs],
     hv_succ := fun _ ↦ rfl, hu_succ := fun _ ↦ rfl }⟩

end PsALMDC

/-! ### Subproblem Optimality, Stopping Criterion, and Bounded-Parameter Convergence -/

namespace PsALMDCIterates

variable {n m p : ℕ} {P : DCProblem n m p} {alg : PsALMDC n m p}

/-- Existence of explicit subgradients `t^{k+1} ∈ ∂g(x^{k+1})` and `ω_i^{k+1} ∈ ∂c_i(x^{k+1})`
certifying first-order optimality of `x^{k+1}` in the proximal subproblem at iteration `k`. -/
theorem exists_subgradients_subproblem (iter : PsALMDCIterates P alg) (k : ℕ) :
    ∃ (tNext : EuclideanSpace ℝ (Fin n)) (ωNext : Fin m → EuclideanSpace ℝ (Fin n)),
      tNext ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (P.g z : EReal)) (iter.x (k + 1)) ∧
      (∀ i, ωNext i ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (P.c i z : EReal)) (iter.x (k + 1))) ∧
      -(tNext - iter.s k + P.eqMatTransposeVec (iter.mu (k + 1)) +
          (∑ i : Fin m, iter.lam (k + 1) i • ωNext i) +
          iter.sigma k • matMulVec (alg.Q k) (iter.x (k + 1) - iter.x k)) ∈
        Optimization.normalCone P.C (iter.x (k + 1)) := by
  have hlin := P.convexOn_linAugLag (iter.rho_pos k) (iter.x k) (iter.s k) (iter.u k) (iter.v k)
  have hprox := convexOn_and_hasGradientAt_half_quadForm (alg.hQ_herm k) alg.hlamMin_pos
    (alg.hQ_eig k) (iter.sigma_pos k) (iter.x k)
  have h0 := (Optimization.isMinOn_iff_zero_mem_subdifferential_add_normalCone_of_finiteDimensional
    P.hC_convex (hlin.add hprox.1) (iter.hx_mem k)).mp (iter.hx_min k)
  change (0 : EuclideanSpace ℝ (Fin n)) ∈ TauCeti.subdifferential
    (innerₗ (EuclideanSpace ℝ (Fin n)))
    (fun z ↦ ((P.linAugLag (iter.rho k) (iter.x k) (iter.s k) z (iter.u k) (iter.v k) +
      (iter.sigma k / 2) * quadForm (alg.Q k) (z - iter.x k) : ℝ) : EReal)) (iter.x (k + 1)) +
    Optimization.normalCone P.C (iter.x (k + 1)) at h0
  rw [subdifferential_coe_add hlin hprox.1 (iter.x (k + 1)),
    VariationalAnalysis.subdifferential_coe_eq_singleton_of_hasGradientAt hprox.1
      (hprox.2 (iter.x (k + 1)))] at h0
  obtain ⟨wAll, hwAll, nC, hnC, hsum0⟩ := Set.mem_add.mp h0
  obtain ⟨wLin, hwLin, wProx, hwProx, rfl⟩ := Set.mem_add.mp hwAll
  rw [Set.mem_singleton_iff] at hwProx; subst hwProx
  obtain ⟨tNext, ωNext, htNext, hωNext, rfl⟩ :=
    P.exists_subgradients_of_mem_subdifferential_linAugLag (iter.rho_pos k) hwLin
  refine ⟨tNext, ωNext, htNext, hωNext, ?_⟩
  rw [← iter.hlam_succ k, ← iter.hmu_succ k] at hsum0
  have hnC_eq : nC = -(tNext - iter.s k + P.eqMatTransposeVec (iter.mu (k + 1)) +
      (∑ i : Fin m, iter.lam (k + 1) i • ωNext i) +
      iter.sigma k • matMulVec (alg.Q k) (iter.x (k + 1) - iter.x k)) := by
    have h1 := congrArg (fun z ↦ nC - z) hsum0; abel_nf at h1 ⊢; exact h1.symm
  rwa [← hnC_eq]

/-- Set-valued first-order optimality condition for the proximal augmented Lagrangian subproblem at
iteration `k`. -/
theorem subproblem_optimality (iter : PsALMDCIterates P alg) (k : ℕ) :
    iter.s k - iter.sigma k • matMulVec (alg.Q k) (iter.x (k + 1) - iter.x k) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (P.g z : EReal)) (iter.x (k + 1)) +
        {P.eqMatTransposeVec (iter.mu (k + 1))} +
        (∑ i : Fin m, iter.lam (k + 1) i •
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (P.c i z : EReal)) (iter.x (k + 1))) +
        Optimization.normalCone P.C (iter.x (k + 1)) := by
  obtain ⟨tNext, ωNext, htNext, hωNext, hnC⟩ := iter.exists_subgradients_subproblem k
  exact P.mem_kkt_rhs_of_neg_mem_normalCone htNext hωNext hnC

/-- When the algorithm's stopping criterion holds at iteration `k`, the updated triple
`(x^{k+1}, λ^{k+1}, μ^{k+1})` is a generalized KKT point of `P`. -/
theorem StopsAt.isGeneralizedKKT {iter : PsALMDCIterates P alg} {k : ℕ}
    (hstop : iter.StopsAt k) :
    P.IsGeneralizedKKT (iter.x (k + 1)) (iter.lam (k + 1)) (iter.mu (k + 1)) := by
  obtain ⟨hprox, heq, hmin⟩ := (iter.stopsAt_def k).mp hstop
  obtain ⟨hc, hlam, hcomp⟩ :=
    (P.vecMin_neg_eq_zero_iff (iter.x (k + 1)) (iter.lam (k + 1))).mp hmin
  rw [P.isGeneralizedKKT_def]
  refine ⟨⟨iter.s k, hstop.x_succ_eq ▸ iter.hs_mem k, ?_⟩,
    fun i ↦ ⟨hc i, hlam i, hcomp i⟩, heq, iter.hx_mem k⟩
  have hopt := iter.subproblem_optimality k; rwa [hprox, sub_zero] at hopt

private lemma isBounded_range_fin_pi {m n : ℕ} {f : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i, Bornology.IsBounded (Set.range fun k ↦ f k i)) :
    Bornology.IsBounded (Set.range f) := by
  choose C hC using fun i ↦
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp (hf i)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨∑ i : Fin m, max (C i) 0, fun _ ⟨k, hk⟩ ↦ ?_⟩
  rw [← hk, Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ le_max_right (C i) 0)).mpr fun i ↦
    ((by simpa [Metric.mem_closedBall, dist_zero_right] using hC i ⟨k, rfl⟩ : ‖f k i‖ ≤ C i).trans
      (le_max_left (C i) 0)).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (C j) 0) (Finset.mem_univ i))

private lemma tendsto_finset_sum_nhds {ι E : Type*} [NormedAddCommGroup E]
    (I : Finset ι) {f : ι → ℕ → E} {g : ι → E}
    (hf : ∀ i ∈ I, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun j ↦ ∑ i ∈ I, f i j) atTop (𝓝 (∑ i ∈ I, g i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a K ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a K)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- When `{x^k}` is bounded and `{σ_k}` is bounded above, every accumulation point `x*` of `{x^k}`
admits multipliers `(λ*, μ*)` such that `(x*, λ*, μ*)` is a generalized KKT point of `P` and
`(x^{φ(j)}, λ^{φ(j)}, μ^{φ(j)}) → (x*, λ*, μ*)` along a strictly increasing subsequence `φ`. -/
theorem convergence_bounded (iter : PsALMDCIterates P alg)
    (hx : Bornology.IsBounded (Set.range iter.x))
    (hσ : BddAbove (Set.range iter.sigma))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : MapClusterPt xStar atTop iter.x) :
    ∃ (lamStar : EuclideanSpace ℝ (Fin m)) (muStar : EuclideanSpace ℝ (Fin p)),
      P.IsGeneralizedKKT xStar lamStar muStar ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ (iter.x (φ j), iter.lam (φ j), iter.mu (φ j)))
          atTop (𝓝 (xStar, lamStar, muStar)) := by
  obtain ⟨φ₀, hφ₀, hx_φ₀⟩ := hxStar.tendsto_subseq
  let kSeq : ℕ → ℕ := fun j ↦ φ₀ (j + 1) - 1
  have hkSeq_succ : ∀ j, kSeq j + 1 = φ₀ (j + 1) := fun j ↦
    Nat.sub_add_cancel (le_trans (Nat.le_add_left 1 j) (hφ₀.id_le (j + 1)))
  have hkSeq_mono : StrictMono kSeq := fun a b hab ↦
    Nat.sub_lt_sub_right (le_trans (Nat.le_add_left 1 a) (hφ₀.id_le (a + 1)))
      (hφ₀ (Nat.add_lt_add_right hab 1))
  have hx_ksucc : Tendsto (fun j ↦ iter.x (kSeq j + 1)) atTop (𝓝 xStar) :=
    (hx_φ₀.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by
      dsimp only [Function.comp_apply]; rw [hkSeq_succ j]
  obtain ⟨heq0, hineq0, hstep0, hprox0⟩ :=
    iter.tendsto_feasibility_and_step_zero_of_bddAbove_sigma hx hσ
  obtain ⟨κ, _, _, hconst⟩ := iter.exists_forall_ge_succStep_of_bddAbove_sigma hx hσ
  have hx_k : Tendsto (fun j ↦ iter.x (kSeq j)) atTop (𝓝 xStar) := by
    have hsub := hx_ksucc.sub
      (tendsto_zero_iff_norm_tendsto_zero.mpr (hstep0.comp hkSeq_mono.tendsto_atTop))
    rw [sub_zero] at hsub
    exact hsub.congr fun j ↦ sub_sub_cancel (iter.x (kSeq j + 1)) (iter.x (kSeq j))
  choose tSeq ωSeq ht_mem hω_mem hn_mem using iter.exists_subgradients_subproblem
  have hx_succ_bdd : Bornology.IsBounded (Set.range fun k ↦ iter.x (k + 1)) :=
    hx.subset (by rintro _ ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩)
  have hs_bdd := DCProblem.isBounded_subgradients_of_isBounded hx P.hh iter.hs_mem
  have ht_bdd := DCProblem.isBounded_subgradients_of_isBounded hx_succ_bdd P.hg ht_mem
  have hω_bdd : Bornology.IsBounded (Set.range ωSeq) := isBounded_range_fin_pi fun i ↦
    DCProblem.isBounded_subgradients_of_isBounded hx_succ_bdd (P.hc i) fun k ↦ hω_mem k i
  have hS_bdd := (iter.isBounded_range_u.prod iter.isBounded_range_v).prod
    ((hs_bdd.prod ht_bdd).prod hω_bdd)
  obtain ⟨⟨⟨uStar, vStar⟩, ⟨⟨sStar, tStar⟩, ωStar⟩⟩, _, τ, hτ, htup_lim⟩ :=
    tendsto_subseq_of_bounded hS_bdd
      (x := fun j ↦ ((iter.u (kSeq j), iter.v (kSeq j)),
        ((iter.s (kSeq j), tSeq (kSeq j)), ωSeq (kSeq j))))
      fun j ↦ ⟨⟨⟨kSeq j, rfl⟩, ⟨kSeq j, rfl⟩⟩, ⟨⟨⟨kSeq j, rfl⟩, ⟨kSeq j, rfl⟩⟩, ⟨kSeq j, rfl⟩⟩⟩
  have huv := (continuous_fst.tendsto _).comp htup_lim
  have hstω := (continuous_snd.tendsto _).comp htup_lim
  have hu_lim := (continuous_fst.tendsto _).comp huv
  have hv_lim := (continuous_snd.tendsto _).comp huv
  have hs_lim := ((continuous_fst.comp continuous_fst).tendsto _).comp hstω
  have ht_lim := ((continuous_snd.comp continuous_fst).tendsto _).comp hstω
  have hω_lim := fun i ↦ (((continuous_apply i).comp continuous_snd).tendsto _).comp hstω
  let ψ : ℕ → ℕ := fun j ↦ kSeq (τ j)
  have hψ : StrictMono ψ := hkSeq_mono.comp hτ
  let φ : ℕ → ℕ := fun j ↦ ψ j + 1
  have hφ : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ hab) 1
  have hx_ψ := hx_k.comp hτ.tendsto_atTop
  have hx_φ := hx_ksucc.comp hτ.tendsto_atTop
  have hrho_ψ : Tendsto (fun j ↦ iter.rho (ψ j)) atTop (𝓝 (iter.rho κ)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop κ] with j hj
      exact (hconst (ψ j) (le_trans hj (hψ.id_le j))).2.symm)
  have heq_φ := heq0.comp hφ.tendsto_atTop
  have hineq_ψ := hineq0.comp hψ.tendsto_atTop
  have hmu_lim : Tendsto (fun j ↦ iter.mu (φ j)) atTop (𝓝 vStar) := by
    have h1 := hv_lim.add (hrho_ψ.smul heq_φ); rw [smul_zero, add_zero] at h1
    exact h1.congr fun j ↦ (iter.hmu_succ (ψ j)).symm
  have hlam_lim : Tendsto (fun j ↦ iter.lam (φ j)) atTop (𝓝 uStar) := by
    have h1 := hu_lim.sub (hrho_ψ.smul hineq_ψ); rw [smul_zero, sub_zero] at h1
    exact h1.congr fun j ↦ (iter.lam_eq_sub_min (ψ j)).symm
  refine ⟨uStar, vStar, ?_, φ, hφ, hx_φ.prodMk_nhds (hlam_lim.prodMk_nhds hmu_lim)⟩
  have hsStar := DCProblem.mem_subdifferential_of_tendsto P.hh hx_ψ hs_lim fun j ↦ iter.hs_mem (ψ j)
  have htStar := DCProblem.mem_subdifferential_of_tendsto P.hg hx_φ ht_lim fun j ↦ ht_mem (ψ j)
  have hωStar := fun i ↦
    DCProblem.mem_subdifferential_of_tendsto (P.hc i) hx_φ (hω_lim i) fun j ↦ hω_mem (ψ j) i
  have hn_lim : Tendsto (fun j ↦
      -(tSeq (ψ j) - iter.s (ψ j) + P.eqMatTransposeVec (iter.mu (φ j)) +
        (∑ i : Fin m, iter.lam (φ j) i • ωSeq (ψ j) i) +
        iter.sigma (ψ j) • matMulVec (alg.Q (ψ j)) (iter.x (φ j) - iter.x (ψ j))))
      atTop (𝓝 (-(tStar - sStar + P.eqMatTransposeVec vStar +
        (∑ i : Fin m, uStar i • ωStar i) + 0))) :=
    ((((ht_lim.sub hs_lim).add ((P.continuous_eqMatTransposeVec.tendsto vStar).comp hmu_lim)).add
      (tendsto_finset_sum_nhds Finset.univ fun i _ ↦
        (((PiLp.continuous_apply 2 _ i).tendsto uStar).comp hlam_lim).smul (hω_lim i))).add
      (hprox0.comp hψ.tendsto_atTop)).neg
  obtain ⟨hxStar_C, hnStar⟩ := P.mem_normalCone_C_of_tendsto hx_φ hn_lim fun j ↦ hn_mem (ψ j)
  have hmin_eq0 : vecMin (- P.ineqVec xStar) ((iter.rho κ)⁻¹ • uStar) = 0 :=
    tendsto_nhds_unique ((continuous_vecMin.tendsto _).comp
      (((P.continuous_ineqVec.tendsto xStar).comp hx_φ).neg.prodMk_nhds
        ((hrho_ψ.inv₀ (ne_of_gt (iter.rho_pos κ))).smul hu_lim))) hineq_ψ
  obtain ⟨hc_le, hru_nn, hru_comp⟩ :=
    (P.vecMin_neg_eq_zero_iff xStar ((iter.rho κ)⁻¹ • uStar)).mp hmin_eq0
  have heqStar : P.eqMatVec xStar = P.b := (P.eqMap_eq_zero_iff xStar).mp
    (tendsto_nhds_unique ((P.continuous_eqMap.tendsto xStar).comp hx_φ) heq_φ)
  rw [P.isGeneralizedKKT_def]
  refine ⟨⟨sStar, hsStar, ?_⟩, fun i ↦ ?_, heqStar, hxStar_C⟩
  · have hres := P.mem_kkt_rhs_of_neg_mem_normalCone htStar hωStar hnStar
    rwa [sub_zero] at hres
  · have hρ_pos : 0 < iter.rho κ := iter.rho_pos κ
    have hnn_i : 0 ≤ (iter.rho κ)⁻¹ * uStar i := by simpa using hru_nn i
    have hcomp_i : ((iter.rho κ)⁻¹ * uStar i) * P.c i xStar = 0 := by simpa using hru_comp i
    refine ⟨hc_le i, ?_, ?_⟩
    · have hm := mul_nonneg hρ_pos.le hnn_i
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hρ_pos), one_mul] at hm
    · rw [mul_assoc] at hcomp_i
      exact (mul_eq_zero.mp hcomp_i).resolve_left (inv_ne_zero (ne_of_gt hρ_pos))

/-- Equivalent bounded-penalty formulation: when `{x^k}` is bounded and `{ρ_k}` is bounded above,
every accumulation point `x*` of `{x^k}` yields a generalized KKT triple `(x*, λ*, μ*)` attained
along a strictly increasing primal-dual subsequence. -/
theorem convergence_bounded_of_bddAbove_rho (iter : PsALMDCIterates P alg)
    (hx : Bornology.IsBounded (Set.range iter.x))
    (hρ : BddAbove (Set.range iter.rho))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : MapClusterPt xStar atTop iter.x) :
    ∃ (lamStar : EuclideanSpace ℝ (Fin m)) (muStar : EuclideanSpace ℝ (Fin p)),
      P.IsGeneralizedKKT xStar lamStar muStar ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ (iter.x (φ j), iter.lam (φ j), iter.mu (φ j)))
          atTop (𝓝 (xStar, lamStar, muStar)) :=
  iter.convergence_bounded hx (iter.bddAbove_range_rho_iff_bddAbove_range_sigma.mp hρ) hxStar

end PsALMDCIterates

end Papers.arxiv_2505_15369

end
