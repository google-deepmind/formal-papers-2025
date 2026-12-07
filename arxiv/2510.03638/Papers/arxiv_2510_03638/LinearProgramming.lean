module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Liu, Lisang Ding, Stanley Osher,
   Wotao Yin, "Expressive Power of Implicit Models: Rich Equilibria and Test-Time Scaling",
   arXiv:2510.03638 (v4), https://arxiv.org/abs/2510.03638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2510_03638.GeneralFormLP
public import Papers.arxiv_2510_03638.Necessity
public import Papers.arxiv_2510_03638.StandardFormLP
public import Papers.arxiv_2510_03638.Sufficiency
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Linear Programming Case Study: Main Theorems, Bipartite Encoding, and Implicit Models

This module completes Section 3.3 and Appendix E of Jialin Liu, Lisang Ding, Stanley Osher, and
Wotao Yin, *"Expressive Power of Implicit Models: Rich Equilibria and Test-Time Scaling"*
(`arXiv:2510.03638v4`), under standard Lean axioms:

1. **General-form LP density, uniqueness, and local Lipschitzness (`thm_lp`, Theorem 3.8)**:
   `genLPRegularSet rel` is a dense subset of `genLPFeasibleBoundedSet rel` on which every
   general-form LP admits a unique optimal solution `y_* = genLPSolutionMap rel x`, and the
   solution map `ℱ₃ = genLPSolutionMap rel` is locally Lipschitz on `genLPRegularSet rel`.
2. **Regular implicit model realizability (`coro_lp`, Corollary 3.9)**: existence of a regular
   implicit operator `G(y, x)` whose unique fixed point is `genLPSolutionMap rel x` with global
   Picard iterate convergence on `genLPRegularSet rel`.
3. **Bipartite LP graph representation and implicit GNN encoder–decoder (`lpBipartiteGraph`,
   `isBipartite_lpBipartiteGraph`, `coro_lp_encoderDecoder`)**: canonical
   `SimpleGraph (Fin m ⊕ Fin n)` bipartite representation of Figure 6 (`gnn-deq.tikz`,
   `fig:gnn-diagram`) with constraint features `(b_i, ∘_i)`, variable features `(c_j, l_j, u_j)`,
   and nonzero edge weights `A_{ij}`, plus encoder–decoder realization (`eq:gnn-structure`).
4. **Intended-domain witness (`genLPWitness`, `genLPWitness_mem_regularSet`)**: concrete mixed
   equality-and-inequality 2-variable LP in `genLPRegularSet ![.eq, .le]`.

## Source correspondence

* Section 3.3, Theorem 3.8 (`thm:lp`): `thm_lp`.
* Section 3.3, Corollary 3.9 (`coro:lp`): `coro_lp`.
* Section 3.3, Figure 6 (`fig:gnn-diagram`, `gnn-deq.tikz`) and Equation (`eq:gnn-structure`):
  `lpBipartiteGraph`, `isBipartite_lpBipartiteGraph`, `lpConstraintNodeFeature`,
  `lpVariableNodeFeature`, `lpEdgeWeight`, `coro_lp_encoderDecoder`.
-/

@[expose] public section

namespace Papers.arxiv_2510_03638

open Filter Matrix Metric Set
open scoped BigOperators InnerProductSpace NNReal Topology

section MainLPResults

private lemma thm_lp_le_eqCard {m n : ℕ} (rel : Fin m → RelOp)
    (hnp : n ≤ (eqFinset rel).card) :
    genLPRegularSet (m := m) (n := n) rel ⊆ genLPFeasibleBoundedSet rel ∧
    genLPFeasibleBoundedSet (m := m) (n := n) rel ⊆ closure (genLPRegularSet rel) ∧
    (∀ x ∈ genLPRegularSet (m := m) (n := n) rel,
      IsGenLPOptimal rel (genLPMatrix x) (genLPRhs x) (genLPCost x)
        (genLPLower x) (genLPUpper x) (genLPSolutionMap rel x).ofLp ∧
      ∀ y : Fin n → ℝ,
        IsGenLPOptimal rel (genLPMatrix x) (genLPRhs x) (genLPCost x)
          (genLPLower x) (genLPUpper x) y →
          y = (genLPSolutionMap rel x).ofLp) ∧
    LocallyLipschitzOn (genLPRegularSet (m := m) (n := n) rel) (genLPSolutionMap rel) := by
  classical
  have hreg_eq : genLPRegularSet (m := m) (n := n) rel =
      {x ∈ genLPFeasibleBoundedSet rel |
        LinearIndependent ℝ (fun j : Fin n ↦ fun k : ↥(eqFinset rel) ↦ genLPMatrix x k.1 j)} :=
    genLPRegularSet_eq_of_le rel hnp
  let p := (eqFinset rel).card
  let eEq : Fin p ≃ ↥(eqFinset rel) := (eqFinset rel).equivFin.symm
  have huniq : ∀ x ∈ genLPRegularSet (m := m) (n := n) rel,
      IsGenLPOptimal rel (genLPMatrix x) (genLPRhs x) (genLPCost x)
        (genLPLower x) (genLPUpper x) (genLPSolutionMap rel x).ofLp ∧
      ∀ y : Fin n → ℝ,
        IsGenLPOptimal rel (genLPMatrix x) (genLPRhs x) (genLPCost x)
          (genLPLower x) (genLPUpper x) y →
          y = (genLPSolutionMap rel x).ofLp := by
    intro x hx; rw [hreg_eq] at hx
    obtain ⟨⟨⟨y₀, hy₀⟩, -⟩, hli⟩ := hx
    have hfeas_uniq : ∀ y₁ y₂ : Fin n → ℝ,
        IsGenLPFeasible rel (genLPMatrix x) (genLPRhs x) (genLPLower x) (genLPUpper x) y₁ →
        IsGenLPFeasible rel (genLPMatrix x) (genLPRhs x) (genLPLower x) (genLPUpper x) y₂ →
        y₁ = y₂ := fun y₁ y₂ h₁ h₂ ↦ by
      have hsum : ∑ j : Fin n, (y₁ j - y₂ j) •
          (fun k : ↥(eqFinset rel) ↦ genLPMatrix x k.1 j) = 0 := by
        ext k; have hk1 := h₁.1 k.1; have hk2 := h₂.1 k.1
        rw [(mem_eqFinset_iff.mp k.2)] at hk1 hk2
        have hsub : (genLPMatrix x *ᵥ (y₁ - y₂)) k.1 = 0 := by
          rw [Matrix.mulVec_sub, Pi.sub_apply, hk1, hk2, sub_self]
        rw [Matrix.mulVec, dotProduct] at hsub
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← hsub]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      have h0 := (Fintype.linearIndependent_iff.mp hli) (fun j ↦ y₁ j - y₂ j) hsum
      ext j; exact sub_eq_zero.mp (h0 j)
    have hy₀_opt : IsGenLPOptimal rel (genLPMatrix x) (genLPRhs x) (genLPCost x)
        (genLPLower x) (genLPUpper x) y₀ :=
      ⟨hy₀, fun y' hy' ↦ by rw [hfeas_uniq y' y₀ hy' hy₀]⟩
    have hsol_opt : IsGenLPOptimal rel (genLPMatrix x) (genLPRhs x) (genLPCost x)
        (genLPLower x) (genLPUpper x) (genLPSolutionMap rel x).ofLp :=
      Classical.epsilon_spec (p := fun y : Fin n → ℝ ↦
        IsGenLPOptimal rel (genLPMatrix x) (genLPRhs x) (genLPCost x)
          (genLPLower x) (genLPUpper x) y) ⟨y₀, hy₀_opt⟩
    exact ⟨hsol_opt, fun y hy ↦ hfeas_uniq y _ hy.1 hsol_opt.1⟩
  refine ⟨fun x hx ↦ (hreg_eq ▸ hx).1, ?_, huniq, ?_⟩
  · intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨⟨y₀, hy₀⟩, -⟩ := hx
    let Ap : Matrix (Fin p) (Fin n) ℝ := Matrix.of fun k j ↦ genLPMatrix x (eEq k).1 j
    let M₀ : EuclideanSpace ℝ (Fin n × Fin p) := WithLp.toLp 2 fun q ↦ Apᵀ q.1 q.2
    let AOf : EuclideanSpace ℝ (Fin n × Fin p) → EuclideanSpace ℝ (Fin m × Fin n) := fun Mv ↦
      WithLp.toLp 2 fun q ↦
        if hi : q.1 ∈ eqFinset rel then Mv (q.2, (eqFinset rel).equivFin ⟨q.1, hi⟩)
        else genLPMatrix x q.1 q.2
    let bOf : EuclideanSpace ℝ (Fin n × Fin p) → EuclideanSpace ℝ (Fin m) := fun Mv ↦
      WithLp.toLp 2 fun i ↦
        if i ∈ eqFinset rel then ∑ j : Fin n, AOf Mv (i, j) * y₀ j else genLPRhs x i
    let Φ : EuclideanSpace ℝ (Fin n × Fin p) → GenLPParam m n := fun Mv ↦
      mkGenLPParam (Matrix.of fun i j ↦ AOf Mv (i, j)) (bOf Mv)
        (genLPCost x) (genLPLower x) (genLPUpper x)
    have hAOf_cont : Continuous AOf :=
      (WithLp.linearEquiv 2 ℝ (Fin m × Fin n → ℝ)).symm.toContinuousLinearMap.continuous.comp
        (continuous_pi fun q ↦ by
          by_cases hi : q.1 ∈ eqFinset rel
          · simp only [hi, ↓reduceDIte]; exact PiLp.continuous_apply 2 _ _
          · simp only [hi, ↓reduceDIte]; exact continuous_const)
    have hbOf_cont : Continuous bOf :=
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap.continuous.comp
        (continuous_pi fun i ↦ by
          by_cases hi : i ∈ eqFinset rel
          · simp only [hi, ↓reduceIte]
            exact continuous_sum_fin fun j ↦
              ((PiLp.continuous_apply 2 _ (i, j)).comp hAOf_cont).mul continuous_const
          · simp only [hi, ↓reduceIte]; exact continuous_const)
    have hΦ_cont : Continuous Φ := continuous_mkGenLPParam.comp
      (hAOf_cont.prodMk (hbOf_cont.prodMk (continuous_const.prodMk
        (continuous_const.prodMk continuous_const))))
    have hΦ_M₀ : Φ M₀ = x := by
      have hA0 : (Matrix.of fun i j ↦ AOf M₀ (i, j)) = genLPMatrix x := by
        ext i j; dsimp only [Matrix.of_apply, AOf]
        split_ifs with hi
        · simp [M₀, Ap, eEq]
        · rfl
      have hb0 : bOf M₀ = genLPRhs x := by
        apply WithLp.ofLp_injective 2; ext i; dsimp only [bOf]
        split_ifs with hi
        · have hk := hy₀.1 i; rw [(mem_eqFinset_iff.mp hi)] at hk
          have h1 : ∑ j : Fin n, AOf M₀ (i, j) * y₀ j = (genLPMatrix x *ᵥ y₀) i := by
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h1' : AOf M₀ (i, j) = genLPMatrix x i j := by
              simpa using congrArg (fun M ↦ M i j) hA0
            rw [h1']
          rw [h1, hk]
        · rfl
      dsimp only [Φ]; rw [hA0, hb0, mkGenLPParam_self]
    obtain ⟨δM, hδM_pos, hδM⟩ := Metric.continuousAt_iff.mp hΦ_cont.continuousAt ε hε
    obtain ⟨M', hM'_dist, hM'_li⟩ := exists_close_fullRowRank hnp Apᵀ hδM_pos
    let M'v : EuclideanSpace ℝ (Fin n × Fin p) := WithLp.toLp 2 fun q ↦ M' q.1 q.2
    have hy₀_feas' : IsGenLPFeasible rel (Matrix.of fun i j ↦ AOf M'v (i, j)) (bOf M'v)
        (genLPLower x) (genLPUpper x) y₀ := by
      refine ⟨fun i ↦ ?_, hy₀.2⟩
      cases hrel : rel i
      · have hi : i ∈ eqFinset rel := by simp [hrel]
        simp [bOf, hi, Matrix.mulVec, dotProduct]
      · have hi : i ∉ eqFinset rel := by simp [hrel]
        have h1 := hy₀.1 i; rw [hrel] at h1
        simpa [bOf, AOf, hrel, Matrix.mulVec, dotProduct] using h1
    have hx'_reg : Φ M'v ∈ genLPRegularSet rel := by
      rw [hreg_eq]
      refine ⟨⟨⟨y₀, by simpa [Φ] using hy₀_feas'⟩,
          by simpa [Φ] using genLP_bddBelow rel _ _ _ _ _⟩, ?_⟩
      rw [Fintype.linearIndependent_iff]; intro α hα
      have hsum : ∑ j : Fin n, α j • M' j = 0 := by
        ext k
        have hk_eq : rel (eEq k).1 = .eq := mem_eqFinset_iff.mp (eEq k).2
        simpa [Φ, AOf, M'v, hk_eq, eEq] using congrFun hα (eEq k)
      exact Fintype.linearIndependent_iff.mp hM'_li α hsum
    exact ⟨Φ M'v, hx'_reg, by rw [dist_comm, ← hΦ_M₀]; exact hδM (by rwa [dist_eq_norm])⟩
  · intro xBar hxBar
    have hxBar' := hxBar; rw [hreg_eq] at hxBar'
    let linAeq : GenLPParam m n →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ (Matrix.of fun k j ↦
            genLPMatrix x (eEq k).1 j).toEuclideanLin.toContinuousLinearMap
          map_add' := fun x₁ x₂ ↦ by
            ext v k
            simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, genLPMatrix_apply, add_mul,
              Finset.sum_add_distrib]
          map_smul' := fun r x ↦ by
            ext v k
            simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, genLPMatrix_apply, mul_assoc,
              ← Finset.mul_sum] }
    let linBeq : GenLPParam m n →L[ℝ] EuclideanSpace ℝ (Fin p) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ genLPRhs x (eEq k).1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    let A₀ : Matrix (Fin p) (Fin n) ℝ := Matrix.of fun k j ↦ genLPMatrix xBar (eEq k).1 j
    have hATA_unit : IsUnit (A₀ᵀ * A₀).det := by
      refine (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_)
      intro v₁ v₂ hv
      have hmul0 : (A₀ᵀ * A₀) *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
      have hsq0 : ∑ k : Fin p, ((A₀ *ᵥ (v₁ - v₂)) k) ^ 2 = 0 := by
        have hd : (v₁ - v₂) ⬝ᵥ ((A₀ᵀ * A₀) *ᵥ (v₁ - v₂)) = 0 := by rw [hmul0, dotProduct_zero]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hd
        simpa [dotProduct, sq] using hd
      have hA0 : ∀ k : Fin p, (A₀ *ᵥ (v₁ - v₂)) k = 0 := fun k ↦
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq0 k
          (Finset.mem_univ k))
      have hsum : ∑ j : Fin n, (v₁ j - v₂ j) •
          (fun i : ↥(eqFinset rel) ↦ genLPMatrix xBar i.1 j) = 0 := by
        ext i; have hk := hA0 (eEq.symm i)
        simp only [A₀, Matrix.mulVec, dotProduct, Matrix.of_apply, eEq.apply_symm_apply i] at hk
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← hk]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have h0 := (Fintype.linearIndependent_iff.mp hxBar'.2) (fun j ↦ v₁ j - v₂ j) hsum
      ext j; exact sub_eq_zero.mp (h0 j)
    let B₀ : Matrix (Fin n) (Fin p) ℝ := (A₀ᵀ * A₀)⁻¹ * A₀ᵀ
    let B₀CLM : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      B₀.toEuclideanLin.toContinuousLinearMap
    have hleft_inv : ∀ v : EuclideanSpace ℝ (Fin n), B₀CLM (linAeq xBar v) = v := fun v ↦ by
      apply WithLp.ofLp_injective 2; change B₀ *ᵥ (A₀ *ᵥ v.ofLp) = v.ofLp
      rw [Matrix.mulVec_mulVec, show B₀ * A₀ = 1 by
        dsimp [B₀]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hATA_unit], Matrix.one_mulVec]
    have hsol_eq : ∀ x ∈ genLPRegularSet rel,
        linAeq x (genLPSolutionMap rel x) = linBeq x := fun x hx ↦ by
      apply WithLp.ofLp_injective 2; ext k
      have hk := (huniq x hx).1.1.1 (eEq k).1
      rw [(mem_eqFinset_iff.mp (eEq k).2)] at hk; exact hk
    let δ : ℝ := 1 / (2 * (‖B₀CLM‖ * ‖linAeq‖ + 1))
    have hδ_pos : 0 < δ := by positivity
    have hprod_le : ‖B₀CLM‖ * ‖linAeq‖ * δ ≤ 1 / 2 := by
      dsimp [δ]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg B₀CLM, norm_nonneg linAeq]
    let Cy : ℝ := 2 * ‖B₀CLM‖ * (‖linBeq xBar‖ + ‖linBeq‖ * δ)
    have hy_bdd : ∀ x ∈ genLPRegularSet rel ∩ Metric.closedBall xBar δ,
        ‖genLPSolutionMap rel x‖ ≤ Cy := fun x hx ↦ by
      have hx_dist : ‖x - xBar‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2
      have hid_y : genLPSolutionMap rel x =
          B₀CLM (linBeq x - linAeq (x - xBar) (genLPSolutionMap rel x)) := by
        conv_lhs => rw [← hleft_inv (genLPSolutionMap rel x)]
        congr 1
        rw [← hsol_eq x hx.1, map_sub, FunLike.coe_sub, Pi.sub_apply]; abel
      have hbeq_le : ‖linBeq x‖ ≤ ‖linBeq xBar‖ + ‖linBeq‖ * δ := by
        have hsplit : linBeq x = linBeq xBar + linBeq (x - xBar) := by
          rw [← map_add]; congr 1; abel
        rw [hsplit]
        linarith [norm_add_le (linBeq xBar) (linBeq (x - xBar)),
          (linBeq.le_opNorm (x - xBar)).trans (mul_le_mul_of_nonneg_left hx_dist (norm_nonneg _))]
      have h1 : ‖B₀CLM (linBeq x)‖ ≤ ‖B₀CLM‖ * (‖linBeq xBar‖ + ‖linBeq‖ * δ) :=
        (B₀CLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left hbeq_le (norm_nonneg _))
      have h2 : ‖B₀CLM (linAeq (x - xBar) (genLPSolutionMap rel x))‖ ≤
          (1 / 2) * ‖genLPSolutionMap rel x‖ := by
        calc ‖B₀CLM (linAeq (x - xBar) (genLPSolutionMap rel x))‖
            ≤ ‖B₀CLM‖ * ((‖linAeq‖ * δ) * ‖genLPSolutionMap rel x‖) :=
              (B₀CLM.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
                (((linAeq (x - xBar)).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right ((linAeq.le_opNorm _).trans (by gcongr))
                    (norm_nonneg _))) (norm_nonneg _)
          _ = (‖B₀CLM‖ * ‖linAeq‖ * δ) * ‖genLPSolutionMap rel x‖ := by ring
          _ ≤ (1 / 2) * ‖genLPSolutionMap rel x‖ := by gcongr
      have h3 : ‖genLPSolutionMap rel x‖ ≤
          ‖B₀CLM (linBeq x)‖ + ‖B₀CLM (linAeq (x - xBar) (genLPSolutionMap rel x))‖ := by
        conv_lhs => rw [hid_y]
        rw [map_sub]; exact norm_sub_le _ _
      dsimp [Cy]; linarith
    let L_lip : ℝ := 2 * ‖B₀CLM‖ * (‖linBeq‖ + ‖linAeq‖ * Cy)
    have hL_nn : 0 ≤ L_lip := by positivity
    refine ⟨Real.toNNReal L_lip, genLPRegularSet rel ∩ Metric.closedBall xBar δ,
      Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds xBar hδ_pos)),
      LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    rw [Real.coe_toNNReal L_lip hL_nn, dist_eq_norm, dist_eq_norm]
    set y₁ := genLPSolutionMap rel x₁; set y₂ := genLPSolutionMap rel x₂
    have hid_diff : y₁ - y₂ = B₀CLM (linBeq (x₁ - x₂) - linAeq (x₁ - xBar) (y₁ - y₂) -
        linAeq (x₁ - x₂) y₂) := by
      conv_lhs => rw [← hleft_inv (y₁ - y₂)]
      congr 1
      have he1 : linBeq x₁ = linAeq x₁ y₁ := (hsol_eq x₁ hx₁.1).symm
      have he2 : linBeq x₂ = linAeq x₂ y₂ := (hsol_eq x₂ hx₂.1).symm
      simp only [map_sub, he1, he2, FunLike.coe_sub, Pi.sub_apply]
      abel
    have hx₁_dist : ‖x₁ - xBar‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx₁.2
    have hb1 : ‖B₀CLM (linBeq (x₁ - x₂))‖ ≤ ‖B₀CLM‖ * ‖linBeq‖ * ‖x₁ - x₂‖ := by
      calc ‖B₀CLM (linBeq (x₁ - x₂))‖ ≤ ‖B₀CLM‖ * (‖linBeq‖ * ‖x₁ - x₂‖) :=
            (B₀CLM.le_opNorm _).trans (by gcongr; exact linBeq.le_opNorm _)
        _ = ‖B₀CLM‖ * ‖linBeq‖ * ‖x₁ - x₂‖ := by ring
    have hb2 : ‖B₀CLM (linAeq (x₁ - xBar) (y₁ - y₂))‖ ≤ (1 / 2) * ‖y₁ - y₂‖ := by
      calc ‖B₀CLM (linAeq (x₁ - xBar) (y₁ - y₂))‖
          ≤ ‖B₀CLM‖ * ((‖linAeq‖ * δ) * ‖y₁ - y₂‖) :=
            (B₀CLM.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
              (((linAeq (x₁ - xBar)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right ((linAeq.le_opNorm _).trans (by gcongr))
                  (norm_nonneg _))) (norm_nonneg _)
        _ = (‖B₀CLM‖ * ‖linAeq‖ * δ) * ‖y₁ - y₂‖ := by ring
        _ ≤ (1 / 2) * ‖y₁ - y₂‖ := by gcongr
    have hb3 : ‖B₀CLM (linAeq (x₁ - x₂) y₂)‖ ≤ ‖B₀CLM‖ * ‖linAeq‖ * Cy * ‖x₁ - x₂‖ := by
      calc ‖B₀CLM (linAeq (x₁ - x₂) y₂)‖
          ≤ ‖B₀CLM‖ * ((‖linAeq‖ * ‖x₁ - x₂‖) * Cy) :=
            (B₀CLM.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
              (((linAeq (x₁ - x₂)).le_opNorm _).trans
                (mul_le_mul (linAeq.le_opNorm _) (hy_bdd x₂ hx₂) (norm_nonneg _)
                  (by positivity))) (norm_nonneg _)
        _ = ‖B₀CLM‖ * ‖linAeq‖ * Cy * ‖x₁ - x₂‖ := by ring
    have htri : ‖y₁ - y₂‖ ≤ ‖B₀CLM (linBeq (x₁ - x₂))‖ +
        ‖B₀CLM (linAeq (x₁ - xBar) (y₁ - y₂))‖ + ‖B₀CLM (linAeq (x₁ - x₂) y₂)‖ := by
      have hy_eq : y₁ - y₂ = B₀CLM (linBeq (x₁ - x₂)) - B₀CLM (linAeq (x₁ - xBar) (y₁ - y₂)) -
          B₀CLM (linAeq (x₁ - x₂) y₂) := by
        conv_lhs => rw [hid_diff]
        rw [map_sub, map_sub]
      conv_lhs => rw [hy_eq]
      linarith [norm_sub_le (B₀CLM (linBeq (x₁ - x₂)) - B₀CLM (linAeq (x₁ - xBar) (y₁ - y₂)))
          (B₀CLM (linAeq (x₁ - x₂) y₂)),
        norm_sub_le (B₀CLM (linBeq (x₁ - x₂))) (B₀CLM (linAeq (x₁ - xBar) (y₁ - y₂)))]
    dsimp [L_lip]; linarith

/-- General-form LP regularity and density: `genLPRegularSet rel` is contained in and dense in
`genLPFeasibleBoundedSet rel`, every instance in `genLPRegularSet rel` admits a unique optimal
solution `genLPSolutionMap rel x`, and `genLPSolutionMap rel` is locally Lipschitz on
`genLPRegularSet rel`. -/
theorem thm_lp (m n : ℕ) (rel : Fin m → RelOp) :
    genLPRegularSet (m := m) (n := n) rel ⊆ genLPFeasibleBoundedSet rel ∧
    genLPFeasibleBoundedSet (m := m) (n := n) rel ⊆ closure (genLPRegularSet rel) ∧
    (∀ x ∈ genLPRegularSet (m := m) (n := n) rel,
      IsGenLPOptimal rel (genLPMatrix x) (genLPRhs x) (genLPCost x)
        (genLPLower x) (genLPUpper x) (genLPSolutionMap rel x).ofLp ∧
      ∀ y : Fin n → ℝ,
        IsGenLPOptimal rel (genLPMatrix x) (genLPRhs x) (genLPCost x)
          (genLPLower x) (genLPUpper x) y →
          y = (genLPSolutionMap rel x).ofLp) ∧
    LocallyLipschitzOn (genLPRegularSet (m := m) (n := n) rel) (genLPSolutionMap rel) := by
  classical
  by_cases hnp : n ≤ (eqFinset rel).card
  · exact thm_lp_le_eqCard rel hnp
  · have hreg_eq : genLPRegularSet (m := m) (n := n) rel =
        {x ∈ genLPFeasibleBoundedSet rel |
          ∃ (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin (genLPConDim rel n))),
            let θ := genLPToTheta rel x
            IsNLPKKTPoint (eqFinset rel).card (fun _ ↦ 0) (genLPConstraint rel n)
              θ.1 θ.2.1 θ.2.2 y lam ∧
            nlpActiveI2 (eqFinset rel).card (genLPConstraint rel n) θ.2.1 θ.2.2 y lam = ∅ ∧
            (nlpActiveI1 (eqFinset rel).card (genLPConstraint rel n) θ.2.1 θ.2.2 y lam).card = n ∧
            LinearIndependent ℝ
              (fun i : ↥(nlpActiveI1 (eqFinset rel).card (genLPConstraint rel n)
                  θ.2.1 θ.2.2 y lam) ↦ genLPGradVec rel θ.2.1 i.1)} :=
      genLPRegularSet_eq_of_not_le rel hnp
    have hp_lt : (eqFinset rel).card < n := Nat.lt_of_not_ge hnp
    let p := (eqFinset rel).card; let q := (leFinset rel).card
    let eEq : Fin p ≃ ↥(eqFinset rel) := (eqFinset rel).equivFin.symm
    let eLe : Fin q ≃ ↥(leFinset rel) := (leFinset rel).equivFin.symm
    have huniq : ∀ x ∈ genLPRegularSet (m := m) (n := n) rel,
        IsGenLPOptimal rel (genLPMatrix x) (genLPRhs x) (genLPCost x)
          (genLPLower x) (genLPUpper x) (genLPSolutionMap rel x).ofLp ∧
        ∀ y : Fin n → ℝ,
          IsGenLPOptimal rel (genLPMatrix x) (genLPRhs x) (genLPCost x)
            (genLPLower x) (genLPUpper x) y →
            y = (genLPSolutionMap rel x).ofLp := by
      intro x hx; rw [hreg_eq] at hx
      obtain ⟨-, yBar, lamBar, hkkt, -, hcard, hli⟩ := hx
      obtain ⟨hyBar_opt, hterm_le⟩ := isGenLPOptimal_of_isNLPKKTPoint rel hkkt
      have hun : ∀ y' : Fin n → ℝ,
          IsGenLPOptimal rel (genLPMatrix x) (genLPRhs x) (genLPCost x)
            (genLPLower x) (genLPUpper x) y' → y' = yBar.ofLp := fun y' hy' ↦ by
        let y'E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y'
        have hc_eq : (genLPCost x).ofLp ⬝ᵥ y' = (genLPCost x).ofLp ⬝ᵥ yBar.ofLp :=
          le_antisymm (hy'.2 _ hyBar_opt.1) (hyBar_opt.2 _ hy'.1)
        have hc_in : ⟪(genLPToTheta rel x).1, y'E - yBar⟫_ℝ = 0 := by
          rw [inner_sub_right]
          have hdot : ∀ v : EuclideanSpace ℝ (Fin n),
              ⟪(genLPToTheta rel x).1, v⟫_ℝ = (genLPCost x).ofLp ⬝ᵥ v.ofLp :=
            fun v ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm]
          rw [hdot, hdot]; exact sub_eq_zero.mpr hc_eq
        have hst := congrArg (fun u ↦ ⟪u, y'E - yBar⟫_ℝ) hkkt.1
        rw [nlpGradY_zero, add_zero, inner_zero_left, inner_add_left, hc_in, zero_add,
          sum_inner] at hst
        have hsum0 : ∑ idx : Fin (genLPConDim rel n),
            lamBar idx * ⟪genLPGradVec rel (genLPToTheta rel x).2.1 idx, y'E - yBar⟫_ℝ = 0 := by
          simpa [real_inner_smul_left, nlpGradY_genLPConstraint] using hst
        have hterm0 : ∀ idx : Fin (genLPConDim rel n),
            lamBar idx * ⟪genLPGradVec rel (genLPToTheta rel x).2.1 idx, y'E - yBar⟫_ℝ = 0 :=
          fun idx ↦ (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦
            hterm_le y'E hy'.1 i).mp hsum0 idx (Finset.mem_univ idx)
        have horth : ∀ idx ∈ nlpActiveI1 p (genLPConstraint rel n)
            (genLPToTheta rel x).2.1 (genLPToTheta rel x).2.2 yBar lamBar,
            ⟪genLPGradVec rel (genLPToTheta rel x).2.1 idx, y'E - yBar⟫_ℝ = 0 := by
          intro idx hidx
          simp only [mem_nlpActiveI1_iff] at hidx
          rcases hidx with hlt | ⟨_, _, hpos⟩
          · obtain ⟨hy'_eq, _⟩ := (isGenLPFeasible_iff_constraints rel x y'E).mp hy'.1
            have h1 := hy'_eq idx hlt; have h2 := hkkt.2.1 idx hlt
            simp only [genLPConstraint_apply] at h1 h2; rw [inner_sub_right, h1, h2, sub_self]
          · exact (mul_eq_zero.mp (hterm0 idx)).resolve_left hpos.ne'
        exact congrArg WithLp.ofLp
          (sub_eq_zero.mp (ortho_eq_zero_of_card_eq_linearIndependent hcard hli horth))
      have hsol_opt : IsGenLPOptimal rel (genLPMatrix x) (genLPRhs x) (genLPCost x)
          (genLPLower x) (genLPUpper x) (genLPSolutionMap rel x).ofLp :=
        Classical.epsilon_spec (p := fun y : Fin n → ℝ ↦
          IsGenLPOptimal rel (genLPMatrix x) (genLPRhs x) (genLPCost x)
            (genLPLower x) (genLPUpper x) y) ⟨yBar.ofLp, hyBar_opt⟩
      exact ⟨hsol_opt, fun y hy ↦ (hun y hy).trans (hun _ hsol_opt).symm⟩
    refine ⟨fun x hx ↦ (hreg_eq ▸ hx).1, ?_, huniq, ?_⟩
    · intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨⟨y₀, hy₀⟩, -⟩ := hx
      let y₀E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y₀
      let Ap : Matrix (Fin p) (Fin n) ℝ := Matrix.of fun k j ↦ genLPMatrix x (eEq k).1 j
      let Ap₀ : EuclideanSpace ℝ (Fin p × Fin n) := WithLp.toLp 2 fun r ↦ Ap r.1 r.2
      let u₀ : EuclideanSpace ℝ (Fin (genLPConDim rel n)) := (genLPToTheta rel x).2.2
      let wOf : EuclideanSpace ℝ (Fin p × Fin n) → EuclideanSpace ℝ (Fin m × Fin n) := fun Apv ↦
        WithLp.toLp 2 fun r ↦
          if hi : r.1 ∈ eqFinset rel then Apv (((eqFinset rel).equivFin ⟨r.1, hi⟩), r.2)
          else genLPMatrix x r.1 r.2
      let bFrom : EuclideanSpace ℝ (Fin (genLPConDim rel n)) → EuclideanSpace ℝ (Fin m) := fun uV ↦
        WithLp.toLp 2 fun i ↦
          if hi : i ∈ eqFinset rel then
            uV (Fin.castAdd ((leFinset rel).card + (n + n)) ((eqFinset rel).equivFin ⟨i, hi⟩))
          else
            uV (Fin.natAdd (eqFinset rel).card (Fin.castAdd (n + n)
              ((leFinset rel).equivFin ⟨i, mem_leFinset_of_notMem_eqFinset hi⟩)))
      let lFrom : EuclideanSpace ℝ (Fin (genLPConDim rel n)) → EuclideanSpace ℝ (Fin n) := fun uV ↦
        WithLp.toLp 2 fun j ↦
          -uV (Fin.natAdd (eqFinset rel).card (Fin.natAdd (leFinset rel).card (Fin.castAdd n j)))
      let uUpFrom : EuclideanSpace ℝ (Fin (genLPConDim rel n)) → EuclideanSpace ℝ (Fin n) :=
        fun uV ↦ WithLp.toLp 2 fun j ↦
          uV (Fin.natAdd (eqFinset rel).card (Fin.natAdd (leFinset rel).card (Fin.natAdd n j)))
      let Ψ : EuclideanSpace ℝ (Fin p × Fin n) × EuclideanSpace ℝ (Fin (genLPConDim rel n)) ×
          EuclideanSpace ℝ (Fin n) → GenLPParam m n := fun q' ↦
        mkGenLPParam (Matrix.of fun i j ↦ wOf q'.1 (i, j)) (bFrom q'.2.1) q'.2.2
          (lFrom q'.2.1) (uUpFrom q'.2.1)
      have hwOf_cont : Continuous wOf :=
        (WithLp.linearEquiv 2 ℝ (Fin m × Fin n → ℝ)).symm.toContinuousLinearMap.continuous.comp
          (continuous_pi fun r ↦ by
            by_cases hi : r.1 ∈ eqFinset rel
            · simp only [hi, ↓reduceDIte]; exact PiLp.continuous_apply 2 _ _
            · simp only [hi, ↓reduceDIte]; exact continuous_const)
      have hbFrom_cont : Continuous bFrom :=
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap.continuous.comp
          (continuous_pi fun i ↦ by
            by_cases hi : i ∈ eqFinset rel
            · simp only [hi, ↓reduceDIte]; exact PiLp.continuous_apply 2 _ _
            · simp only [hi, ↓reduceDIte]; exact PiLp.continuous_apply 2 _ _)
      have hlFrom_cont : Continuous lFrom :=
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.continuous.comp
          (continuous_pi fun j ↦ (PiLp.continuous_apply 2 _ _).neg)
      have huUp_cont : Continuous uUpFrom :=
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.continuous.comp
          (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ _)
      have hΨ_cont : Continuous Ψ := continuous_mkGenLPParam.comp
        ((hwOf_cont.comp continuous_fst).prodMk
          ((hbFrom_cont.comp (continuous_fst.comp continuous_snd)).prodMk
            ((continuous_snd.comp continuous_snd).prodMk
              ((hlFrom_cont.comp (continuous_fst.comp continuous_snd)).prodMk
                (huUp_cont.comp (continuous_fst.comp continuous_snd))))))
      have hu_round : ∀ uV : EuclideanSpace ℝ (Fin (genLPConDim rel n)),
          genLPRhsVec rel (bFrom uV) (lFrom uV) (uUpFrom uV) = uV := fun uV ↦ by
        apply WithLp.ofLp_injective 2; ext idx
        refine idx.addCases (fun k ↦ ?_) (Fin.addCases (fun k ↦ ?_)
          (Fin.addCases
            (fun j ↦ by simp only [genLPRhsVec_natAdd_natAdd_castAdd, lFrom, neg_neg])
            (fun j ↦ by simp only [genLPRhsVec_natAdd_natAdd_natAdd, uUpFrom])))
        · rw [genLPRhsVec_castAdd]; dsimp only [bFrom]
          split_ifs with h
          · have hk : (eqFinset rel).equivFin ⟨((eqFinset rel).equivFin.symm k).1, h⟩ = k :=
              (eqFinset rel).equivFin.symm.symm_apply_apply k
            rw [hk]
          · exact absurd ((eqFinset rel).equivFin.symm k).2 h
        · rw [genLPRhsVec_natAdd_castAdd]; dsimp only [bFrom]
          split_ifs with h
          · exact absurd h (Finset.disjoint_right.mp (eqFinset_disjoint_leFinset rel)
              ((leFinset rel).equivFin.symm k).2)
          · have hk : (leFinset rel).equivFin
                ⟨((leFinset rel).equivFin.symm k).1, mem_leFinset_of_notMem_eqFinset h⟩ = k :=
              (leFinset rel).equivFin.symm.symm_apply_apply k
            rw [hk]
      have hΨ_base : Ψ (Ap₀, u₀, genLPCost x) = x := by
        have hA0 : (Matrix.of fun i j ↦ wOf Ap₀ (i, j)) = genLPMatrix x := by
          ext i j; dsimp only [Matrix.of_apply, wOf]
          split_ifs with hi
          · simp [Ap₀, Ap, eEq]
          · rfl
        have hb0 : bFrom u₀ = genLPRhs x := by
          apply WithLp.ofLp_injective 2; ext i; dsimp only [bFrom]
          split_ifs with hi
          · dsimp only [p, q, u₀]; simp
          · dsimp only [p, q, u₀]; simp
        have hl0 : lFrom u₀ = genLPLower x := by
          apply WithLp.ofLp_injective 2; ext j
          dsimp only [lFrom, p, q, u₀]; simp
        have hu0 : uUpFrom u₀ = genLPUpper x := by
          apply WithLp.ofLp_injective 2; ext j
          dsimp only [uUpFrom, p, q, u₀]; simp
        dsimp only [Ψ]; rw [hA0, hb0, hl0, hu0, mkGenLPParam_self]
      obtain ⟨δΨ, hδΨ_pos, hδΨ⟩ := Metric.continuousAt_iff.mp hΨ_cont.continuousAt ε hε
      let uCenterOf : EuclideanSpace ℝ (Fin p × Fin n) × ℝ →
          EuclideanSpace ℝ (Fin (genLPConDim rel n)) := fun pair ↦ WithLp.toLp 2 <|
        Fin.addCases (fun k ↦ ∑ j : Fin n, pair.1 (k, j) * y₀ j)
          (Fin.addCases
            (fun k ↦ u₀ (Fin.natAdd (eqFinset rel).card (Fin.castAdd (n + n) k)) + pair.2)
            (Fin.addCases
              (fun j ↦ u₀ (Fin.natAdd (eqFinset rel).card
                (Fin.natAdd (leFinset rel).card (Fin.castAdd n j))) + pair.2)
              (fun j ↦ u₀ (Fin.natAdd (eqFinset rel).card
                (Fin.natAdd (leFinset rel).card (Fin.natAdd n j))) + pair.2)))
      have huC_cont : Continuous uCenterOf :=
        (WithLp.linearEquiv 2 ℝ (Fin (genLPConDim rel n) → ℝ)).symm.toContinuousLinearMap
          |>.continuous.comp <| continuous_pi <| Fin.addCases
            (fun k ↦ by
              simp only [Fin.addCases_left]
              exact continuous_sum_fin fun j ↦
                ((PiLp.continuous_apply 2 _ (k, j)).comp continuous_fst).mul continuous_const)
            (Fin.addCases
              (fun k ↦ by
                simp only [Fin.addCases_right, Fin.addCases_left]
                exact continuous_const.add continuous_snd)
              (Fin.addCases
                (fun j ↦ by
                  simp only [Fin.addCases_right, Fin.addCases_left]
                  exact continuous_const.add continuous_snd)
                (fun j ↦ by
                  simp only [Fin.addCases_right]
                  exact continuous_const.add continuous_snd)))
      have huC_base : uCenterOf (Ap₀, 0) = u₀ := by
        apply WithLp.ofLp_injective 2; ext idx
        refine idx.addCases (fun k ↦ ?_)
          (Fin.addCases
            (fun k ↦ by simp only [uCenterOf, Fin.addCases_right, Fin.addCases_left, add_zero])
            (Fin.addCases
              (fun j ↦ by simp only [uCenterOf, Fin.addCases_right, Fin.addCases_left, add_zero])
              (fun j ↦ by simp only [uCenterOf, Fin.addCases_right, add_zero])))
        have hk := hy₀.1 (eEq k).1; rw [(mem_eqFinset_iff.mp (eEq k).2)] at hk
        dsimp only [p, q, u₀]
        simp only [uCenterOf, Fin.addCases_left, Ap₀, Ap, Matrix.of_apply,
          genLPToTheta_snd_snd, genLPRhsVec_castAdd]
        simpa [Matrix.mulVec, dotProduct] using hk
      obtain ⟨δC, hδC_pos, hδC⟩ :=
        Metric.continuousAt_iff.mp huC_cont.continuousAt (δΨ / 2) (half_pos hδΨ_pos)
      obtain ⟨Ap', hAp'_dist, hAp'_li⟩ :=
        exists_close_fullRowRank hp_lt.le Ap (lt_min hδΨ_pos hδC_pos)
      let Ap'v : EuclideanSpace ℝ (Fin p × Fin n) := WithLp.toLp 2 fun r ↦ Ap' r.1 r.2
      let t : ℝ := δC / 2
      have ht_pos : 0 < t := half_pos hδC_pos
      let uCenter := uCenterOf (Ap'v, t)
      have huCenter_dist : dist uCenter u₀ < δΨ / 2 := by
        rw [← huC_base]
        refine hδC (max_lt ?_ ?_)
        · rw [dist_eq_norm]; exact hAp'_dist.trans_le (min_le_right _ _)
        · rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hδC_pos
      let w' := wOf Ap'v
      let g' : Fin (genLPConDim rel n) → EuclideanSpace ℝ (Fin n) := genLPGradVec rel w'
      let Mg : ℝ := (∑ idx : Fin (genLPConDim rel n), ‖g' idx‖) + 1
      have hMg_pos : 0 < Mg := by positivity
      let ry : ℝ := t / (2 * Mg)
      have hry_pos : 0 < ry := by positivity
      have hsurj : Function.Surjective Ap'.toEuclideanLin :=
        surjective_toEuclideanLin_of_linearIndependent hAp'_li
      have hnhds : Ap'.toEuclideanLin '' Metric.ball y₀E ry ∈ 𝓝 (Ap'.toEuclideanLin y₀E) :=
        (Ap'.toEuclideanLin.toContinuousLinearMap.isOpenMap hsurj _ Metric.isOpen_ball).mem_nhds
          ⟨y₀E, Metric.mem_ball_self hry_pos, rfl⟩
      obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp hnhds
      let depSubsets : Finset (Finset (Fin (genLPConDim rel n))) :=
        Finset.univ.filter fun S ↦ ¬ LinearIndependent ℝ (fun i : ↥S ↦ g' i.1)
      let WS : Finset (Fin (genLPConDim rel n)) →
          Submodule ℝ (EuclideanSpace ℝ (Fin (genLPConDim rel n))) := fun S ↦
        (LinearMap.range
          ({ toFun := fun (y : EuclideanSpace ℝ (Fin n)) (i : ↥S) ↦ ⟪g' i.1, y⟫_ℝ
             map_add' := fun y₁ y₂ ↦ by ext i; exact inner_add_right (g' i.1) y₁ y₂
             map_smul' := fun r y ↦ by
               ext i; exact real_inner_smul_right (g' i.1) y r } :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (↥S → ℝ))).comap
        ({ toFun := fun (uV : EuclideanSpace ℝ (Fin (genLPConDim rel n))) (i : ↥S) ↦ uV i.1
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } :
          EuclideanSpace ℝ (Fin (genLPConDim rel n)) →ₗ[ℝ] (↥S → ℝ))
      have hWS_proper : ∀ S ∈ depSubsets, WS S ≠ ⊤ := fun S hS htop ↦ by
        have hdep : ¬ LinearIndependent ℝ (fun i : ↥S ↦ g' i.1) := (Finset.mem_filter.mp hS).2
        rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
        obtain ⟨α, hα_sum, i₀, hi₀_ne⟩ := hdep
        let uTest : EuclideanSpace ℝ (Fin (genLPConDim rel n)) :=
          WithLp.toLp 2 fun idx ↦ if idx = i₀.1 then 1 else 0
        obtain ⟨y, hy⟩ : uTest ∈ WS S := htop.symm ▸ Submodule.mem_top
        have h1 : ∑ i : ↥S, α i * ⟪g' i.1, y⟫_ℝ = 0 := by
          rw [← Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left (g' i.1) y (α i),
            ← sum_inner, hα_sum, inner_zero_left]
        have h2 : ∑ i : ↥S, α i * ⟪g' i.1, y⟫_ℝ = α i₀ := by
          simp_rw [show ∀ i : ↥S, ⟪g' i.1, y⟫_ℝ = uTest i.1 from congrFun hy]
          rw [Finset.sum_eq_single i₀]
          · simp [uTest]
          · intro i _ hi; have hne : i.1 ≠ i₀.1 := fun h ↦ hi (Subtype.ext h); simp [uTest, hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        exact hi₀_ne (h2.symm.trans h1)
      let η_u : ℝ := min η (min (t / 2) (δΨ / 2))
      have hηu_pos : 0 < η_u := lt_min hη_pos (lt_min (half_pos ht_pos) (half_pos hδΨ_pos))
      obtain ⟨u', hu'_dist, hu'_notMem⟩ := exists_dist_lt_notMem_submodules depSubsets WS
        hWS_proper uCenter hηu_pos
      let smallSpans : Finset (Finset (Fin (genLPConDim rel n))) :=
        Finset.univ.filter fun J ↦ J.card < n
      have hspan_proper : ∀ J ∈ smallSpans,
          Submodule.span ℝ (g' '' (J : Set (Fin (genLPConDim rel n)))) ≠ ⊤ := fun J hJ htop ↦ by
        have hcard : J.card < n := (Finset.mem_filter.mp hJ).2
        have hfin : Module.finrank ℝ
            (Submodule.span ℝ (g' '' (J : Set (Fin (genLPConDim rel n))))) ≤ J.card := by
          refine (finrank_span_le_card (R := ℝ) _).trans ?_
          rw [Set.toFinset_image]; exact Finset.card_image_le.trans (by simp)
        rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfin; omega
      obtain ⟨c', hc'_dist, hc'_notMem⟩ := exists_dist_lt_notMem_submodules smallSpans
        (fun J ↦ Submodule.span ℝ (g' '' (J : Set (Fin (genLPConDim rel n))))) hspan_proper
        (genLPCost x) hδΨ_pos
      let x' : GenLPParam m n := Ψ (Ap'v, u', c')
      have hθ'_eq : genLPToTheta rel x' = (c', w', u') := by
        ext1
        · simp [x', Ψ]
        · ext1
          · apply WithLp.ofLp_injective 2; ext ⟨i, j⟩; simp [x', Ψ, w']
          · simp [x', Ψ, hu_round]
      have hx'_feas : ∃ y : Fin n → ℝ,
          IsGenLPFeasible rel (genLPMatrix x') (genLPRhs x') (genLPLower x') (genLPUpper x') y := by
        have hu'_eq_dist : dist (WithLp.toLp 2 fun k : Fin p ↦ u' (Fin.castAdd (q + (n + n)) k))
            (Ap'.toEuclideanLin y₀E) < η := by
          have hle : ‖(WithLp.toLp 2 fun k : Fin p ↦ u' (Fin.castAdd (q + (n + n)) k)) -
              Ap'.toEuclideanLin y₀E‖ ≤ ‖u' - uCenter‖ := by
            have hsq : ‖(WithLp.toLp 2 fun k : Fin p ↦ u' (Fin.castAdd (q + (n + n)) k)) -
                Ap'.toEuclideanLin y₀E‖ ^ 2 ≤ ‖u' - uCenter‖ ^ 2 := by
              simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
                Fin.sum_univ_add, uCenter, uCenterOf, Fin.addCases_left, Matrix.toLpLin_apply,
                Matrix.mulVec, dotProduct, Ap'v]
              exact le_add_of_nonneg_right (by positivity)
            nlinarith [norm_nonneg ((WithLp.toLp 2 fun k : Fin p ↦
              u' (Fin.castAdd (q + (n + n)) k)) - Ap'.toEuclideanLin y₀E),
              norm_nonneg (u' - uCenter)]
          rw [dist_eq_norm]
          exact hle.trans_lt ((dist_eq_norm u' uCenter ▸ hu'_dist).trans_le (min_le_left _ _))
        obtain ⟨yf, hyf_ball, hyf_eq⟩ := hη_sub hu'_eq_dist
        refine ⟨yf.ofLp, (isGenLPFeasible_iff_constraints rel x' yf).mpr ?_⟩
        dsimp only; rw [hθ'_eq]
        refine ⟨Fin.addCases (fun k _ ↦ ?_) (fun s hs ↦ by simp at hs),
          Fin.addCases (fun k hk ↦ absurd k.isLt (not_lt_of_ge (by simpa using hk)))
            (fun s _ ↦ ?_)⟩
        · have hk := congrFun (congrArg WithLp.ofLp hyf_eq) k
          simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] at hk
          dsimp only [p, q]
          simp only [genLPConstraint_apply, genLPGradVec_castAdd, PiLp.inner_apply,
            RCLike.inner_apply, RCLike.conj_to_real]
          have hrow_Ap' : ∀ j : Fin n,
              w' (((eqFinset rel).equivFin.symm k).1, j) = Ap' k j := fun j ↦ by
            have h1 : (eqFinset rel).equivFin
                ⟨((eqFinset rel).equivFin.symm k).1, ((eqFinset rel).equivFin.symm k).2⟩ = k :=
              (eqFinset rel).equivFin.symm.symm_apply_apply k
            change (if hi : ((eqFinset rel).equivFin.symm k).1 ∈ eqFinset rel then
              Ap'v.ofLp ((eqFinset rel).equivFin ⟨((eqFinset rel).equivFin.symm k).1, hi⟩, j)
              else genLPMatrix x ((eqFinset rel).equivFin.symm k).1 j) = Ap' k j
            split_ifs with hi
            · rw [h1]
            · exact absurd ((eqFinset rel).equivFin.symm k).2 hi
          simp_rw [hrow_Ap', mul_comm (yf.ofLp _)]; exact hk
        · let idx := Fin.natAdd p s
          have hy₀_con := ((isGenLPFeasible_iff_constraints rel x y₀E).mp hy₀).2 idx
            (Nat.le_add_right _ _)
          have hg_eq : g' idx = genLPGradVec rel (genLPToTheta rel x).2.1 idx :=
            genLPGradVec_congr_of_ge rel (Nat.le_add_right _ _) fun i hi j ↦ by
              have hne : rel i ≠ .eq := mt mem_eqFinset_iff.mpr hi
              simp [w', wOf, hne]
          have hy₀_le : ⟪g' idx, y₀E⟫_ℝ ≤ u₀ idx := by
            rw [hg_eq, ← genLPConstraint_apply rel n idx ((genLPToTheta rel x).2.1, y₀E)]
            exact hy₀_con
          have hcenter_eq : uCenter idx = u₀ idx + t := by
            dsimp only [idx, uCenter, uCenterOf, p]
            refine s.addCases (fun _ ↦ ?_) (Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_)) <;>
              simp only [Fin.addCases_left, Fin.addCases_right]
          have hdiff_y : ⟪g' idx, yf - y₀E⟫_ℝ < t / 2 := by
            have hle1 := abs_real_inner_le_norm (g' idx) (yf - y₀E)
            have hle2 : ‖g' idx‖ < Mg := by
              dsimp [Mg]
              have := Finset.single_le_sum (fun i _ ↦ norm_nonneg (g' i)) (Finset.mem_univ idx)
              linarith
            have hle3 : ‖yf - y₀E‖ < ry := by simpa [Metric.mem_ball, dist_eq_norm] using hyf_ball
            have hprod : ‖g' idx‖ * ‖yf - y₀E‖ < Mg * ry :=
              mul_lt_mul'' hle2 hle3 (norm_nonneg _) (norm_nonneg _)
            have hMg_ry : Mg * ry = t / 2 := by dsimp [ry]; field_simp [hMg_pos.ne']
            linarith [(abs_le.mp hle1).2]
          have hu'_coord : |u' idx - uCenter idx| < t / 2 := by
            have h1 : |u' idx - uCenter idx| ≤ ‖u' - uCenter‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u' - uCenter) idx
            exact h1.trans_lt ((dist_eq_norm u' uCenter ▸ hu'_dist).trans_le
              ((min_le_right _ _).trans (min_le_left _ _)))
          have hsplit : ⟪g' idx, yf⟫_ℝ = ⟪g' idx, y₀E⟫_ℝ + ⟪g' idx, yf - y₀E⟫_ℝ := by
            rw [← inner_add_right, add_sub_cancel]
          change ⟪g' idx, yf⟫_ℝ ≤ u' idx
          linarith [(abs_lt.mp hu'_coord).1]
      obtain ⟨yStar, lamStar, hkkt⟩ := exists_genLP_kkt_of_feasible rel hx'_feas
      rw [hθ'_eq] at hkkt
      let I1 := nlpActiveI1 p (genLPConstraint rel n) w' u' yStar lamStar
      let I2 := nlpActiveI2 p (genLPConstraint rel n) w' u' yStar lamStar
      have hact_li : LinearIndependent ℝ (fun i : ↥(I1 ∪ I2) ↦ g' i.1) := by
        by_contra hdep
        apply hu'_notMem (I1 ∪ I2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdep⟩)
        refine ⟨yStar, ?_⟩
        ext ⟨idx, hidx⟩
        rcases Finset.mem_union.mp hidx with h1 | h2
        · simp only [I1, mem_nlpActiveI1_iff] at h1
          exact h1.elim (hkkt.2.1 idx) fun h ↦ h.2.1
        · simp only [I2, mem_nlpActiveI2_iff] at h2
          exact h2.2.1
      have hcard_union : (I1 ∪ I2).card ≤ n := by
        have h := hact_li.fintype_card_le_finrank
        rwa [Fintype.card_coe, finrank_euclideanSpace_fin] at h
      have hc'_span : c' ∈ Submodule.span ℝ (g' '' (I1 : Set (Fin (genLPConDim rel n)))) := by
        have hst := hkkt.1; rw [nlpGradY_zero, add_zero] at hst
        have hc'_eq : c' = ∑ idx ∈ I1, (-lamStar idx) • g' idx := by
          have h1 : c' = -∑ idx : Fin (genLPConDim rel n), lamStar idx • g' idx := by
            simpa [nlpGradY_genLPConstraint, g'] using eq_neg_of_add_eq_zero_left hst
          rw [h1, ← Finset.sum_neg_distrib]; simp_rw [← neg_smul]
          refine (Finset.sum_subset (Finset.subset_univ I1) fun idx _ hnot ↦ ?_).symm
          have hlam0 : lamStar idx = 0 := by
            by_cases hlt : idx.val < p
            · exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hlt⟩))
            · obtain ⟨hle_u, hnn_l, hcs_l⟩ := hkkt.2.2 idx (not_lt.mp hlt)
              rcases lt_or_eq_of_le hle_u with hstrict | hact
              · exact (mul_eq_zero.mp hcs_l).resolve_right (sub_ne_zero.mpr hstrict.ne)
              · by_contra hne
                exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Or.inr ⟨not_lt.mp hlt, hact, lt_of_le_of_ne hnn_l (Ne.symm hne)⟩⟩)
          rw [hlam0, neg_zero, zero_smul]
        rw [hc'_eq]
        exact Submodule.sum_mem _ fun idx hidx ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, hidx, rfl⟩)
      have hcard_I1_ge : n ≤ I1.card := by
        by_contra hlt
        exact hc'_notMem I1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩)
          hc'_span
      have hdisj : Disjoint I1 I2 := Finset.disjoint_left.mpr fun idx h1 h2 ↦ by
        simp only [I1, I2, mem_nlpActiveI1_iff, mem_nlpActiveI2_iff] at h1 h2
        rcases h1 with hlt | ⟨_, _, hpos⟩ <;> [omega; linarith [h2.2.2]]
      have hcard_sum : I1.card + I2.card ≤ n :=
        (Finset.card_union_of_disjoint hdisj).symm ▸ hcard_union
      have hI2_empty : I2 = ∅ := Finset.card_eq_zero.mp (by omega)
      have hI1_card : I1.card = n := by omega
      have hI1_li : LinearIndependent ℝ (fun i : ↥I1 ↦ g' i.1) := by
        rwa [hI2_empty, Finset.union_empty] at hact_li
      have hx'_reg : x' ∈ genLPRegularSet rel := by
        rw [hreg_eq]
        refine ⟨⟨hx'_feas, genLP_bddBelow _ _ _ _ _ _⟩, yStar, lamStar, ?_⟩
        dsimp only; rw [hθ'_eq]; exact ⟨hkkt, hI2_empty, hI1_card, hI1_li⟩
      refine ⟨x', hx'_reg, ?_⟩
      rw [dist_comm, ← hΨ_base]
      refine hδΨ (max_lt ?_ (max_lt ?_ hc'_dist))
      · rw [dist_eq_norm]; exact hAp'_dist.trans_le (min_le_left _ _)
      · calc dist u' u₀ ≤ dist u' uCenter + dist uCenter u₀ := dist_triangle _ _ _
          _ < δΨ / 2 + δΨ / 2 := add_lt_add
              (hu'_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))) huCenter_dist
          _ = δΨ := add_halves δΨ
    · intro xBar hxBar
      have hxBar' := hxBar; rw [hreg_eq] at hxBar'
      obtain ⟨-, yBar, lamBar, hkkt, hI2, hcard, hli⟩ := hxBar'
      set θBar := genLPToTheta rel xBar
      have hlicq : LinearIndependent ℝ
          (fun i : ↥(nlpActiveI1 p (genLPConstraint rel n) θBar.2.1 θBar.2.2 yBar lamBar ∪
              nlpActiveI2 p (genLPConstraint rel n) θBar.2.1 θBar.2.2 yBar lamBar) ↦
            nlpGradY (genLPConstraint rel n i.1) θBar.2.1 yBar) := by
        rw [hI2, Finset.union_empty]; simpa [nlpGradY_genLPConstraint] using hli
      have hsosc : ∀ y' : EuclideanSpace ℝ (Fin n), y' ≠ 0 →
          (∀ i ∈ nlpActiveI1 p (genLPConstraint rel n) θBar.2.1 θBar.2.2 yBar lamBar,
            ⟪y', nlpGradY (genLPConstraint rel n i) θBar.2.1 yBar⟫_ℝ = 0) →
          0 < ⟪y', nlpLagrangianHessY (fun _ ↦ 0) (genLPConstraint rel n)
            θBar.2.1 yBar lamBar y'⟫_ℝ := by
        intro y' hy'_ne horth; exfalso; apply hy'_ne
        exact ortho_eq_zero_of_card_eq_linearIndependent hcard hli fun i hi ↦ by
          rw [real_inner_comm, ← nlpGradY_genLPConstraint rel i θBar.2.1 yBar]
          exact horth i hi
      obtain ⟨δ, hδ_pos, r_z, -, L_lip, hL_nn, sol, -, hsol_kkt, -, hsol_lip⟩ :=
        lemma_lp_regular p (contDiff_const (c := (0 : ℝ))) (contDiff_genLPConstraint rel n)
          hkkt hlicq hsosc
      refine ⟨Real.toNNReal L_lip, genLPRegularSet rel ∩ Metric.closedBall xBar δ,
        Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds xBar hδ_pos)),
        LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
      have heq_sol : ∀ x ∈ genLPRegularSet rel ∩ Metric.closedBall xBar δ,
          genLPSolutionMap rel x = (sol (genLPToTheta rel x)).1 := fun x hx ↦ by
        have hθ : genLPToTheta rel x ∈ Metric.closedBall θBar δ :=
          (dist_genLPToTheta_le rel x xBar).trans (Metric.mem_closedBall.mp hx.2)
        have hy_opt := (isGenLPOptimal_of_isNLPKKTPoint rel (hsol_kkt _ hθ).2.2).1
        exact (WithLp.ofLp_injective 2 ((huniq x hx.1).2 _ hy_opt)).symm
      rw [heq_sol x₁ hx₁, heq_sol x₂ hx₂, Real.coe_toNNReal L_lip hL_nn]
      have hθ₁ : genLPToTheta rel x₁ ∈ Metric.closedBall θBar δ :=
        (dist_genLPToTheta_le rel x₁ xBar).trans (Metric.mem_closedBall.mp hx₁.2)
      have hθ₂ : genLPToTheta rel x₂ ∈ Metric.closedBall θBar δ :=
        (dist_genLPToTheta_le rel x₂ xBar).trans (Metric.mem_closedBall.mp hx₂.2)
      calc dist (sol (genLPToTheta rel x₁)).1 (sol (genLPToTheta rel x₂)).1
          ≤ dist (sol (genLPToTheta rel x₁)) (sol (genLPToTheta rel x₂)) := le_max_left _ _
        _ ≤ L_lip * dist (genLPToTheta rel x₁) (genLPToTheta rel x₂) := hsol_lip _ hθ₁ _ hθ₂
        _ ≤ L_lip * dist x₁ x₂ := mul_le_mul_of_nonneg_left (dist_genLPToTheta_le rel x₁ x₂) hL_nn

/-- Existence of a regular implicit operator `G(y, x)` whose fixed-point set equals
`{genLPSolutionMap rel x}` and whose Picard iterates converge globally to `genLPSolutionMap rel x`
for every `x ∈ genLPRegularSet rel`. -/
theorem coro_lp (m n : ℕ) (rel : Fin m → RelOp) :
    ∃ G : EuclideanSpace ℝ (Fin n) → GenLPParam m n → EuclideanSpace ℝ (Fin n),
      IsRegularImplicitOp (genLPRegularSet rel) G ∧
      (∀ x ∈ genLPRegularSet rel, ∀ y : EuclideanSpace ℝ (Fin n),
        G y x = y ↔ y = genLPSolutionMap rel x) ∧
      (∀ x ∈ genLPRegularSet rel, ∀ y₀ : EuclideanSpace ℝ (Fin n),
        Tendsto (implicitIterate G y₀ x) atTop (𝓝 (genLPSolutionMap rel x))) :=
  exists_isRegularImplicitOp_of_locallyLipschitzOn (thm_lp m n rel).2.2.2


/-! ### Bipartite LP Graph Representation (`gnn-deq.tikz`) and Implicit Encoder–Decoder -/

/-- Canonical bipartite graph `SimpleGraph (Fin m ⊕ Fin n)` of an LP constraint matrix `A`:
constraint nodes `Sum.inl i` (`W_i`) and variable nodes `Sum.inr j` (`V_j`) are adjacent if and
only if `A i j ≠ 0`. -/
def lpBipartiteGraph {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    SimpleGraph (Fin m ⊕ Fin n) where
  Adj := Sum.elim
    (fun i ↦ Sum.elim (fun _ ↦ False) (fun j ↦ A i j ≠ 0))
    (fun j ↦ Sum.elim (fun i ↦ A i j ≠ 0) (fun _ ↦ False))
  symm := ⟨fun u v h ↦ by rcases u with i | j <;> rcases v with i' | j' <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with i | j <;> exact h⟩

@[simp]
lemma lpBipartiteGraph_adj_inl_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    (lpBipartiteGraph A).Adj (Sum.inl i) (Sum.inr j) ↔ A i j ≠ 0 := Iff.rfl

/-- Every LP constraint-variable graph `lpBipartiteGraph A` is bipartite between constraint nodes
`W_1, ..., W_m` and variable nodes `V_1, ..., V_n`. -/
theorem isBipartite_lpBipartiteGraph {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (lpBipartiteGraph A).IsBipartite :=
  ⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ 1), fun {u v} huv ↦ by
    rcases u with i | j <;> rcases v with i' | j'
    · exact False.elim huv
    · dsimp only [Sum.elim_inl, Sum.elim_inr]; decide
    · dsimp only [Sum.elim_inl, Sum.elim_inr]; decide
    · exact False.elim huv⟩

/-- Static constraint-node feature `(b_i, ∘_i)` carried by constraint vertex `W_i`. -/
def lpConstraintNodeFeature {m n : ℕ} (rel : Fin m → RelOp) (x : GenLPParam m n) (i : Fin m) :
    ℝ × RelOp :=
  (genLPRhs x i, rel i)

/-- Static variable-node feature `(c_j, l_j, u_j)` carried by variable vertex `V_j`. -/
def lpVariableNodeFeature {m n : ℕ} (x : GenLPParam m n) (j : Fin n) : ℝ × ℝ × ℝ :=
  (genLPCost x j, genLPLower x j, genLPUpper x j)

/-- Edge weight `A_{ij}` between constraint vertex `W_i` and variable vertex `V_j`. -/
def lpEdgeWeight {m n : ℕ} (x : GenLPParam m n) (i : Fin m) (j : Fin n) : ℝ :=
  genLPMatrix x i j

/-- Encoder–decoder implicit realization of `genLPSolutionMap rel` on `genLPRegularSet rel` via
globally Lipschitz `Q₁, Q₂` and regular `G` on `Q₁ '' genLPRegularSet rel` with scalar variable
states `z ∈ ℝ^n`. -/
theorem coro_lp_encoderDecoder (m n : ℕ) (rel : Fin m → RelOp) :
    ∃ (Q₁ : GenLPParam m n → GenLPParam m n)
      (Q₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (G : EuclideanSpace ℝ (Fin n) → GenLPParam m n → EuclideanSpace ℝ (Fin n)),
      (∃ K₁ : ℝ≥0, LipschitzWith K₁ Q₁) ∧
      (∃ K₂ : ℝ≥0, LipschitzWith K₂ Q₂) ∧
      IsRegularImplicitOp (Q₁ '' genLPRegularSet rel) G ∧
      (∀ x ∈ genLPRegularSet rel,
        (∃! z : EuclideanSpace ℝ (Fin n), G z (Q₁ x) = z) ∧
        ∀ z : EuclideanSpace ℝ (Fin n), G z (Q₁ x) = z → Q₂ z = genLPSolutionMap rel x) ∧
      (∀ x ∈ genLPRegularSet rel, ∀ z₀ : EuclideanSpace ℝ (Fin n),
        Tendsto (encoderDecoderIterate Q₁ Q₂ G z₀ x) atTop (𝓝 (genLPSolutionMap rel x))) :=
  exists_encoderDecoder_of_locallyLipschitzOn (thm_lp m n rel).2.2.2

/-- Concrete nondegenerate 2-variable mixed equality-and-inequality general-form LP witness
`min -y₀` subject to `y₀ + y₁ = 2`, `y₀ ≤ 1`, and `0 ≤ y ≤ 3`, with unique solution `(1, 1)`. -/
def genLPWitness : GenLPParam 2 2 :=
  mkGenLPParam (Matrix.of ![![1, 1], ![1, 0]]) (WithLp.toLp 2 ![2, 1])
    (WithLp.toLp 2 ![-1, 0]) (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![3, 3])

/-- Intended-domain verification that `genLPWitness` belongs to `genLPRegularSet ![.eq, .le]`, has
unique optimal solution `(1, 1)`, and admits a regular implicit operator via `coro_lp`. -/
theorem genLPWitness_mem_regularSet :
    genLPWitness ∈ genLPRegularSet ![RelOp.eq, RelOp.le] ∧
      genLPSolutionMap ![RelOp.eq, RelOp.le] genLPWitness = WithLp.toLp 2 ![1, 1] := by
  let rel : Fin 2 → RelOp := ![RelOp.eq, RelOp.le]
  have hWA : genLPMatrix genLPWitness = Matrix.of ![![1, 1], ![1, 0]] :=
    genLPMatrix_mkGenLPParam _ _ _ _ _
  have hWb : genLPRhs genLPWitness = WithLp.toLp 2 ![2, 1] := genLPRhs_mkGenLPParam _ _ _ _ _
  have hWc : genLPCost genLPWitness = WithLp.toLp 2 ![-1, 0] := genLPCost_mkGenLPParam _ _ _ _ _
  have hWl : genLPLower genLPWitness = WithLp.toLp 2 ![0, 0] := genLPLower_mkGenLPParam _ _ _ _ _
  have hWu : genLPUpper genLPWitness = WithLp.toLp 2 ![3, 3] := genLPUpper_mkGenLPParam _ _ _ _ _
  generalize genLPWitness = x at hWA hWb hWc hWl hWu ⊢
  have heqF : eqFinset rel = {0} := by ext i; fin_cases i <;> simp [rel]
  have hleF : leFinset rel = {1} := by ext i; fin_cases i <;> simp [rel]
  have hp1 : (eqFinset rel).card = 1 := by rw [heqF]; rfl
  have hq1 : (leFinset rel).card = 1 := by rw [hleF]; rfl
  have heEq0 : ∀ k : Fin (eqFinset rel).card, ((eqFinset rel).equivFin.symm k).1 = 0 := fun k ↦
    Finset.mem_singleton.mp (heqF ▸ ((eqFinset rel).equivFin.symm k).2)
  have heLe0 : ∀ k : Fin (leFinset rel).card, ((leFinset rel).equivFin.symm k).1 = 1 := fun k ↦
    Finset.mem_singleton.mp (hleF ▸ ((leFinset rel).equivFin.symm k).2)
  have hnot_le : ¬ (2 ≤ (eqFinset rel).card) := by omega
  let yBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let lamBar : EuclideanSpace ℝ (Fin (genLPConDim rel 2)) := WithLp.toLp 2 <|
    Fin.addCases (fun _ ↦ (0 : ℝ))
      (Fin.addCases (fun _ ↦ (1 : ℝ))
        (Fin.addCases (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ))))
  let θ := genLPToTheta rel x
  have hkkt : IsNLPKKTPoint (eqFinset rel).card (fun _ ↦ 0) (genLPConstraint rel 2)
      θ.1 θ.2.1 θ.2.2 yBar lamBar := by
    refine ⟨?_, Fin.addCases (fun k _ ↦ ?_) (fun s hs ↦ by simp at hs),
      Fin.addCases (fun k hk ↦ absurd k.isLt (not_lt_of_ge (by simpa using hk)))
        (Fin.addCases (fun k _ ↦ ?_) (Fin.addCases (fun j _ ↦ ?_) (fun j _ ↦ ?_)))⟩
    · apply WithLp.ofLp_injective 2; ext j
      rw [nlpGradY_zero, add_zero]
      dsimp only [θ]
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply,
        nlpGradY_genLPConstraint, Fin.sum_univ_add, lamBar, genLPToTheta_fst, genLPToTheta_snd_fst,
        genLPGradVec_castAdd, genLPGradVec_natAdd_castAdd, genLPGradVec_natAdd_natAdd_castAdd,
        genLPGradVec_natAdd_natAdd_natAdd, Fin.addCases_left, Fin.addCases_right, zero_mul,
        one_mul, Finset.sum_const_zero, add_zero]
      have h1 : ∑ k : Fin (leFinset rel).card,
          genLPMatrix x ((leFinset rel).equivFin.symm k).1 j =
          genLPMatrix x 1 j := by simp_rw [heLe0]; simp [hq1]
      rw [h1, hWA, hWc]; fin_cases j <;> norm_num
    · dsimp only [θ]
      simp only [genLPConstraint_apply, genLPToTheta_snd_fst, genLPToTheta_snd_snd,
        genLPGradVec_castAdd, genLPRhsVec_castAdd, heEq0 k, hWA, hWb, PiLp.inner_apply,
        Fin.sum_univ_two, yBar]
      norm_num
    · dsimp only [θ]
      simp only [lamBar, genLPConstraint_apply, genLPToTheta_snd_fst, genLPToTheta_snd_snd,
        genLPGradVec_natAdd_castAdd, genLPRhsVec_natAdd_castAdd, Fin.addCases_right,
        Fin.addCases_left, heLe0 k, hWA, hWb, PiLp.inner_apply, Fin.sum_univ_two, yBar]
      norm_num
    · dsimp only [θ]
      simp only [lamBar, genLPConstraint_apply, genLPToTheta_snd_fst, genLPToTheta_snd_snd,
        genLPGradVec_natAdd_natAdd_castAdd, genLPRhsVec_natAdd_natAdd_castAdd,
        Fin.addCases_right, Fin.addCases_left, hWl, PiLp.inner_apply, Fin.sum_univ_two, yBar]
      fin_cases j <;> norm_num
    · dsimp only [θ]
      simp only [lamBar, genLPConstraint_apply, genLPToTheta_snd_fst, genLPToTheta_snd_snd,
        genLPGradVec_natAdd_natAdd_natAdd, genLPRhsVec_natAdd_natAdd_natAdd,
        Fin.addCases_right, hWu, PiLp.inner_apply, Fin.sum_univ_two, yBar]
      fin_cases j <;> norm_num
  let idx0 : Fin (genLPConDim rel 2) := Fin.castAdd _ ⟨0, by omega⟩
  let idx1 : Fin (genLPConDim rel 2) := Fin.natAdd _ (Fin.castAdd _ ⟨0, by omega⟩)
  have hval0 : idx0.val = 0 := rfl
  have hval1 : idx1.val = 1 := by simp [idx1, hp1]
  have hne01 : idx0 ≠ idx1 := fun h ↦ by have := congrArg Fin.val h; omega
  have hI2 : nlpActiveI2 (eqFinset rel).card (genLPConstraint rel 2) θ.2.1 θ.2.2 yBar lamBar =
      ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    refine Fin.addCases (fun k hk ↦ by simp at hk; omega)
      (Fin.addCases (fun k hk ↦ by simp [lamBar] at hk)
        (Fin.addCases
          (fun j hj ↦ by
            dsimp only [θ] at hj
            simp only [mem_nlpActiveI2_iff, genLPConstraint_apply, genLPToTheta_snd_fst,
              genLPToTheta_snd_snd, genLPGradVec_natAdd_natAdd_castAdd,
              genLPRhsVec_natAdd_natAdd_castAdd, hWl, PiLp.inner_apply, Fin.sum_univ_two,
              yBar] at hj
            fin_cases j <;> norm_num at hj)
          (fun j hj ↦ by
            dsimp only [θ] at hj
            simp only [mem_nlpActiveI2_iff, genLPConstraint_apply, genLPToTheta_snd_fst,
              genLPToTheta_snd_snd, genLPGradVec_natAdd_natAdd_natAdd,
              genLPRhsVec_natAdd_natAdd_natAdd, hWu, PiLp.inner_apply, Fin.sum_univ_two,
              yBar] at hj
            fin_cases j <;> norm_num at hj)))
  have hI1 : nlpActiveI1 (eqFinset rel).card (genLPConstraint rel 2) θ.2.1 θ.2.2 yBar lamBar =
      {idx0, idx1} := by
    ext idx
    have hmem_pair : idx ∈ ({idx0, idx1} : Finset _) ↔ idx.val = 0 ∨ idx.val = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hval0, hval1]
    rw [hmem_pair]
    refine idx.addCases (fun k ↦ ?_) (Fin.addCases (fun k ↦ ?_)
      (Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_)))
    · have hk0 : k.val = 0 := by omega
      simp only [mem_nlpActiveI1_iff, Fin.val_castAdd, hk0, hp1]
      norm_num
    · have hk0 : k.val = 0 := by omega
      dsimp only [θ]
      simp only [mem_nlpActiveI1_iff, genLPConstraint_apply, genLPToTheta_snd_fst,
        genLPToTheta_snd_snd, genLPGradVec_natAdd_castAdd, genLPRhsVec_natAdd_castAdd,
        Fin.val_natAdd, Fin.val_castAdd, hk0, hp1, add_zero]
      simp [lamBar, heLe0, hWA, hWb, PiLp.inner_apply, Fin.sum_univ_two, yBar]
    · simp only [mem_nlpActiveI1_iff, Fin.val_natAdd, Fin.val_castAdd, hp1, hq1, lamBar,
        Fin.addCases_right, Fin.addCases_left, lt_self_iff_false, and_false, or_false]
      omega
    · simp only [mem_nlpActiveI1_iff, lamBar, Fin.addCases_right, Fin.val_natAdd, hp1, hq1,
        lt_self_iff_false, and_false, or_false]
      omega
  have hcard : (nlpActiveI1 (eqFinset rel).card (genLPConstraint rel 2)
      θ.2.1 θ.2.2 yBar lamBar).card = 2 := by rw [hI1, Finset.card_pair hne01]
  have hli : LinearIndependent ℝ
      (fun i : ↥(nlpActiveI1 (eqFinset rel).card (genLPConstraint rel 2)
          θ.2.1 θ.2.2 yBar lamBar) ↦ genLPGradVec rel θ.2.1 i.1) := by
    rw [Fintype.linearIndependent_iff]; intro α hα
    let S := nlpActiveI1 (eqFinset rel).card (genLPConstraint rel 2) θ.2.1 θ.2.2 yBar lamBar
    have hS_eq : S = {idx0, idx1} := hI1
    have h0 : idx0 ∈ S := by rw [hS_eq]; simp
    have h1 : idx1 ∈ S := by rw [hS_eq]; simp
    have hg0 : genLPGradVec rel θ.2.1 idx0 = WithLp.toLp 2 ![1, 1] := by
      apply WithLp.ofLp_injective 2; ext j
      dsimp only [idx0, θ]
      simp only [genLPToTheta_snd_fst, genLPGradVec_castAdd, heEq0, hWA]
      fin_cases j <;> rfl
    have hg1 : genLPGradVec rel θ.2.1 idx1 = WithLp.toLp 2 ![1, 0] := by
      apply WithLp.ofLp_injective 2; ext j
      dsimp only [idx1, θ]
      simp only [genLPToTheta_snd_fst, genLPGradVec_natAdd_castAdd, heLe0, hWA]
      fin_cases j <;> rfl
    let f : Fin (genLPConDim rel 2) → EuclideanSpace ℝ (Fin 2) := fun idx ↦
      if h : idx ∈ S then α ⟨idx, h⟩ • genLPGradVec rel θ.2.1 idx else 0
    have hs1 : ∑ i : ↥S, α i • genLPGradVec rel θ.2.1 i.1 = ∑ i : ↥S, f i.1 :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [f]; split_ifs with hi
        · rfl
        · exact absurd i.2 hi
    have hs2 : ∑ i : ↥S, f i.1 = ∑ idx ∈ S, f idx := Finset.sum_coe_sort S f
    have hs3 : ∑ idx ∈ S, f idx = f idx0 + f idx1 := by rw [hS_eq, Finset.sum_pair hne01]
    have hf0 : f idx0 = α ⟨idx0, h0⟩ • genLPGradVec rel θ.2.1 idx0 := by
      dsimp only [f]; split_ifs; rfl
    have hf1 : f idx1 = α ⟨idx1, h1⟩ • genLPGradVec rel θ.2.1 idx1 := by
      dsimp only [f]; split_ifs; rfl
    have hsum_eq : ∑ i : ↥S, α i • genLPGradVec rel θ.2.1 i.1 =
        α ⟨idx0, h0⟩ • genLPGradVec rel θ.2.1 idx0 +
          α ⟨idx1, h1⟩ • genLPGradVec rel θ.2.1 idx1 := by
      rw [hs1, hs2, hs3, hf0, hf1]
    change ∑ i : ↥S, α i • genLPGradVec rel θ.2.1 i.1 = 0 at hα
    rw [hsum_eq, hg0, hg1] at hα
    have hc0 := congrFun (congrArg WithLp.ofLp hα) 0
    have hc1 := congrFun (congrArg WithLp.ofLp hα) 1
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
    intro ⟨idx, hidx⟩
    have hmem_p : idx = idx0 ∨ idx = idx1 := by
      change idx ∈ S at hidx; rw [hS_eq] at hidx; simpa using hidx
    rcases hmem_p with rfl | rfl <;> linarith
  have hyBar_opt := (isGenLPOptimal_of_isNLPKKTPoint rel hkkt).1
  have hmem : x ∈ genLPRegularSet rel := by
    rw [genLPRegularSet_eq_of_not_le rel hnot_le]
    exact ⟨⟨⟨yBar.ofLp, hyBar_opt.1⟩, genLP_bddBelow _ _ _ _ _ _⟩,
      yBar, lamBar, hkkt, hI2, hcard, hli⟩
  refine ⟨hmem, ?_⟩
  apply WithLp.ofLp_injective 2
  exact ((thm_lp 2 2 rel).2.2.1 x hmem).2 yBar.ofLp hyBar_opt |>.symm


end MainLPResults

end Papers.arxiv_2510_03638
