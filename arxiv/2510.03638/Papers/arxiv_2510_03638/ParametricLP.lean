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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm
import PaperLib.Optimization.NonlinearProgramming.GeneralizedIFT
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Parametric NLP Strong Regularity and Linear Perturbation Tools

This module formalizes the parametric nonlinear programming sensitivity lemma (Lemma E.3,
`lemma:lp-regular`) from Appendix E of Jialin Liu, Lisang Ding, Stanley Osher, and Wotao Yin,
*"Expressive Power of Implicit Models: Rich Equilibria and Test-Time Scaling"*
(`arXiv:2510.03638v4`), together with finite-dimensional subspace-avoidance and matrix full-row-rank
perturbation lemmas used in the linear programming case study under standard Lean axioms:

1. **Parametric NLP KKT sensitivity (`lemma_lp_regular`, `\label{lemma:lp-regular}`)**:
   Dontchev–Rockafellar strong regularity and local single-valued Lipschitz continuity of KKT
   solutions under linear independence of active constraint gradients and second-order sufficiency
   on the critical subspace, with `@[simp]` active-set membership lemmas `mem_nlpActiveI1_iff`,
   `mem_nlpActiveI2_iff`, and `mem_nlpActiveI3_iff`.
2. **Subspace avoidance and full-row-rank perturbation**: `exists_dist_lt_notMem_affineSubspaces`,
   `exists_dist_lt_notMem_submodules`, `exists_small_diag_add_isUnit_det`, and
   `exists_close_fullRowRank`.

## Source correspondence

* Appendix E, Lemma E.3 (`\label{lemma:lp-regular}`, lines 1842–1868): `nlpGradY`, `nlpLagrangian`,
  `nlpLagrangianHessY`, `IsNLPKKTPoint`, `nlpActiveI1`, `nlpActiveI2`, `nlpActiveI3`,
  `lemma_lp_regular`.
-/

@[expose] public section

namespace Papers.arxiv_2510_03638

open Filter Matrix Metric Set
open scoped BigOperators InnerProductSpace NNReal Topology

/-! ### 1. Parametric NLP KKT Sensitivity (Lemma E.3, `\label{lemma:lp-regular}`) -/

section ParametricNLP

/-- Partial `y`-gradient of a scalar function `h : W × EuclideanSpace ℝ (Fin n) → ℝ`. -/
noncomputable def nlpGradY {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
    (h : W × EuclideanSpace ℝ (Fin n) → ℝ) (w : W) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    ((fderiv ℝ h (w, y)).comp (ContinuousLinearMap.inr ℝ W (EuclideanSpace ℝ (Fin n))))

@[simp]
lemma inner_nlpGradY {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
    (h : W × EuclideanSpace ℝ (Fin n) → ℝ) (w : W) (y v : EuclideanSpace ℝ (Fin n)) :
    ⟪nlpGradY h w y, v⟫_ℝ = fderiv ℝ h (w, y) (0, v) := by
  simp [nlpGradY]

private lemma contDiff_nlpGradY {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
    {h : W × EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (fun p : W × EuclideanSpace ℝ (Fin n) ↦ nlpGradY h p.1 p.2) := by
  let inrCLM := ContinuousLinearMap.inr ℝ W (EuclideanSpace ℝ (Fin n))
  let compCLM : (W × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (W × EuclideanSpace ℝ (Fin n)) ℝ).flip inrCLM
  have heq : (fun p : W × EuclideanSpace ℝ (Fin n) ↦ nlpGradY h p.1 p.2) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap ∘
      compCLM ∘ fderiv ℝ h := by
    funext p; rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
    |>.contDiff.comp (compCLM.contDiff.comp (hh.fderiv_right (by norm_num)))

lemma hasFDerivAt_partial_y {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
    {h : W × EuclideanSpace ℝ (Fin n) → ℝ} {w : W} {y : EuclideanSpace ℝ (Fin n)}
    (hh : DifferentiableAt ℝ h (w, y)) :
    HasFDerivAt (fun y' ↦ h (w, y'))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (nlpGradY h w y)) y := by
  have h1 : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin n) ↦ (w, y'))
      (ContinuousLinearMap.inr ℝ W (EuclideanSpace ℝ (Fin n))) y :=
    (hasFDerivAt_const w y).prodMk (hasFDerivAt_id y)
  have h2 : HasFDerivAt (fun y' ↦ h (w, y'))
      ((fderiv ℝ h (w, y)).comp (ContinuousLinearMap.inr ℝ W (EuclideanSpace ℝ (Fin n)))) y :=
    hh.hasFDerivAt.comp y h1
  have hL : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (nlpGradY h w y) =
      (fderiv ℝ h (w, y)).comp (ContinuousLinearMap.inr ℝ W (EuclideanSpace ℝ (Fin n))) := by
    simp [nlpGradY]
  rwa [hL]

/-- Parametric nonlinear programming Lagrangian `L(w, y, λ) = g₀(w, y) + ∑ i, λ_i g_i(w, y)`.
-/
def nlpLagrangian {W : Type*} {n d : ℕ} (g₀ : W × EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin d → W × EuclideanSpace ℝ (Fin n) → ℝ) (w : W) (y : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin d)) : ℝ :=
  g₀ (w, y) + ∑ i : Fin d, lam i * g i (w, y)

/-- Partial `yy`-Hessian operator `∇²_{yy} L(w, y, λ)` of `nlpLagrangian g₀ g`. -/
noncomputable def nlpLagrangianHessY {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n d : ℕ}
    (g₀ : W × EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin d → W × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : W) (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fun y' ↦ nlpGradY (fun p ↦ nlpLagrangian g₀ g p.1 p.2 lam) w y') y

/-- First-order KKT optimality conditions for a parametric nonlinear program with equality
constraints indexed by `i.val < r` and inequality constraints indexed by `r ≤ i.val`. -/
def IsNLPKKTPoint {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n d : ℕ}
    (r : ℕ) (g₀ : W × EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin d → W × EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (w : W) (u : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin d)) : Prop :=
  c + nlpGradY g₀ w y + ∑ i : Fin d, lam i • nlpGradY (g i) w y = 0 ∧
    (∀ i : Fin d, i.val < r → g i (w, y) = u i) ∧
    (∀ i : Fin d, r ≤ i.val → g i (w, y) ≤ u i ∧ 0 ≤ lam i ∧ lam i * (g i (w, y) - u i) = 0)

/-- Strongly active constraint index set `I₁` consisting of all equality indices `i < r` and
active inequality indices `r ≤ i` with strictly positive multiplier `0 < λ_i`. -/
noncomputable def nlpActiveI1 {W : Type*} {n d : ℕ} (r : ℕ)
    (g : Fin d → W × EuclideanSpace ℝ (Fin n) → ℝ) (w : W) (u : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun i ↦ i.val < r ∨ (r ≤ i.val ∧ g i (w, y) = u i ∧ 0 < lam i)

@[simp]
lemma mem_nlpActiveI1_iff {W : Type*} {n d : ℕ} (r : ℕ)
    (g : Fin d → W × EuclideanSpace ℝ (Fin n) → ℝ) (w : W) (u : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    i ∈ nlpActiveI1 r g w u y lam ↔
      i.val < r ∨ (r ≤ i.val ∧ g i (w, y) = u i ∧ 0 < lam i) := by
  simp [nlpActiveI1]

/-- Weakly active inequality index set `I₂` consisting of inequality indices `r ≤ i` with
`g_i(w, y) = u_i` and `λ_i = 0`. -/
noncomputable def nlpActiveI2 {W : Type*} {n d : ℕ} (r : ℕ)
    (g : Fin d → W × EuclideanSpace ℝ (Fin n) → ℝ) (w : W) (u : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun i ↦ r ≤ i.val ∧ g i (w, y) = u i ∧ lam i = 0

@[simp]
lemma mem_nlpActiveI2_iff {W : Type*} {n d : ℕ} (r : ℕ)
    (g : Fin d → W × EuclideanSpace ℝ (Fin n) → ℝ) (w : W) (u : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    i ∈ nlpActiveI2 r g w u y lam ↔ r ≤ i.val ∧ g i (w, y) = u i ∧ lam i = 0 := by
  simp [nlpActiveI2]

/-- Inactive inequality index set `I₃` consisting of inequality indices `r ≤ i` with
`g_i(w, y) < u_i` and `λ_i = 0`. -/
noncomputable def nlpActiveI3 {W : Type*} {n d : ℕ} (r : ℕ)
    (g : Fin d → W × EuclideanSpace ℝ (Fin n) → ℝ) (w : W) (u : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun i ↦ r ≤ i.val ∧ g i (w, y) < u i ∧ lam i = 0

@[simp]
lemma mem_nlpActiveI3_iff {W : Type*} {n d : ℕ} (r : ℕ)
    (g : Fin d → W × EuclideanSpace ℝ (Fin n) → ℝ) (w : W) (u : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    i ∈ nlpActiveI3 r g w u y lam ↔ r ≤ i.val ∧ g i (w, y) < u i ∧ lam i = 0 := by
  simp [nlpActiveI3]

private lemma nlpGradY_lagrangian_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n d : ℕ} {g₀ : W × EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin d → W × EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₀ : ContDiff ℝ 2 g₀) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (w : W) (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin d)) :
    nlpGradY (fun p ↦ nlpLagrangian g₀ g p.1 p.2 lam) w y =
      nlpGradY g₀ w y + ∑ i : Fin d, lam i • nlpGradY (g i) w y := by
  apply ext_inner_right ℝ; intro v
  have hd0 : DifferentiableAt ℝ g₀ (w, y) := (hg₀.differentiable (by norm_num)) (w, y)
  have hdi : ∀ i, DifferentiableAt ℝ (g i) (w, y) :=
    fun i ↦ ((hg i).differentiable (by norm_num)) (w, y)
  have hsum : HasFDerivAt (fun p : W × EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin d, lam i * g i p)
      (∑ i : Fin d, lam i • fderiv ℝ (g i) (w, y)) (w, y) := by
    have h := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hdi i).hasFDerivAt.const_mul (lam i)
    convert h using 1
    funext p; simp
  have htot : fderiv ℝ (fun p ↦ nlpLagrangian g₀ g p.1 p.2 lam) (w, y) =
      fderiv ℝ g₀ (w, y) + ∑ i : Fin d, lam i • fderiv ℝ (g i) (w, y) :=
    (hd0.hasFDerivAt.add hsum).fderiv
  rw [inner_nlpGradY, htot, inner_add_left, sum_inner]
  have h1 : (fderiv ℝ g₀ (w, y) + ∑ i : Fin d, lam i • fderiv ℝ (g i) (w, y)) (0, v) =
      fderiv ℝ g₀ (w, y) (0, v) + ∑ i : Fin d, lam i * fderiv ℝ (g i) (w, y) (0, v) := by
    simp
  rw [h1, inner_nlpGradY]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_nlpGradY]

private lemma isVariationalInequalitySol_cone_iff {k : ℕ} (P : Fin k → Prop)
    {v μ : EuclideanSpace ℝ (Fin k)} :
    GameTheory.IsVariationalInequalitySol {x : EuclideanSpace ℝ (Fin k) | ∀ l, P l → 0 ≤ x l}
      (fun _ ↦ v) μ ↔
      (∀ l, P l → 0 ≤ μ l ∧ 0 ≤ v l ∧ μ l * v l = 0) ∧ (∀ l, ¬ P l → v l = 0) := by
  classical
  let basis : Fin k → ℝ → EuclideanSpace ℝ (Fin k) := fun l a ↦
    WithLp.toLp 2 (fun j : Fin k ↦ if j = l then a else 0)
  have hbasis_apply : ∀ (l j : Fin k) (a : ℝ), basis l a j = if j = l then a else 0 :=
    fun _ _ _ ↦ rfl
  have hbasis_inner : ∀ (l : Fin k) (a : ℝ), ⟪v, basis l a⟫_ℝ = a * v l := fun l a ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single l]
    · simp [basis]
    · intro j _ hj; simp [basis, hj]
    · intro hl; exact False.elim (hl (Finset.mem_univ l))
  rw [GameTheory.isVariationalInequalitySol_iff]
  constructor
  · rintro ⟨hmem, hvi⟩
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · have hμl : 0 ≤ μ l := hmem l hl
      have hpos : 0 ≤ v l := by
        let w : EuclideanSpace ℝ (Fin k) := μ + basis l 1
        have hw : ∀ j, P j → 0 ≤ w j := fun j hj ↦ by
          change 0 ≤ μ j + basis l 1 j
          rw [hbasis_apply]
          split_ifs with hjl
          · subst hjl; linarith
          · linarith [hmem j hj]
        have h1 := hvi w hw
        have hdiff : w - μ = basis l 1 := by simp [w]
        rw [hdiff, hbasis_inner, one_mul] at h1
        exact h1
      have hle0 : μ l * v l ≤ 0 := by
        let w : EuclideanSpace ℝ (Fin k) := μ - basis l (μ l)
        have hw : ∀ j, P j → 0 ≤ w j := fun j hj ↦ by
          change 0 ≤ μ j - basis l (μ l) j
          rw [hbasis_apply]
          split_ifs with hjl
          · subst hjl; linarith
          · linarith [hmem j hj]
        have h1 := hvi w hw
        have hdiff : w - μ = -(basis l (μ l)) := by simp [w]
        rw [hdiff, inner_neg_right, hbasis_inner] at h1
        linarith
      exact ⟨hμl, hpos, le_antisymm hle0 (mul_nonneg hμl hpos)⟩
    · let w : EuclideanSpace ℝ (Fin k) := μ - basis l (v l)
      have hw : ∀ j, P j → 0 ≤ w j := fun j hj ↦ by
        have hjl : j ≠ l := fun h ↦ hl (h ▸ hj)
        change 0 ≤ μ j - basis l (v l) j
        rw [hbasis_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hjl h)]
        linarith [hmem j hj]
      have h1 := hvi w hw
      have hdiff : w - μ = -(basis l (v l)) := by simp [w]
      rw [hdiff, inner_neg_right, hbasis_inner] at h1
      nlinarith [sq_nonneg (v l)]
  · rintro ⟨hP, hnotP⟩
    refine ⟨fun l hl ↦ (hP l hl).1, fun w hw ↦ ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonneg fun l _ ↦ ?_
    simp only [RCLike.inner_apply, RCLike.conj_to_real, PiLp.sub_apply]
    by_cases hl : P l
    · obtain ⟨_, hv, hcs⟩ := hP l hl
      have hwl : 0 ≤ w l := hw l hl
      nlinarith
    · rw [hnotP l hl, mul_zero]

private lemma isVariationalInequalitySol_prod_univ_iff' {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {S : Set E₂} {G : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂)} {u : WithLp 2 (E₁ × E₂)} :
    GameTheory.IsVariationalInequalitySol (WithLp.ofLp ⁻¹' (Set.univ ×ˢ S)) G u ↔
      (WithLp.ofLp (G u)).1 = 0 ∧
        GameTheory.IsVariationalInequalitySol S
          (fun _ ↦ (WithLp.ofLp (G u)).2) (WithLp.ofLp u).2 := by
  rw [GameTheory.isVariationalInequalitySol_iff, GameTheory.isVariationalInequalitySol_iff]
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
  refine ⟨fun ⟨huS, hvi⟩ ↦ ⟨?_, huS, fun y hy ↦ ?_⟩, fun ⟨h1, huS, h2⟩ ↦ ⟨huS, fun v hv ↦ ?_⟩⟩
  · let v : WithLp 2 (E₁ × E₂) :=
      WithLp.toLp 2 ((WithLp.ofLp u).1 - (WithLp.ofLp (G u)).1, (WithLp.ofLp u).2)
    have htest := hvi v huS
    have hsub1 : (WithLp.ofLp (v - u)).1 = -(WithLp.ofLp (G u)).1 := by
      change ((WithLp.ofLp u).1 - (WithLp.ofLp (G u)).1) - (WithLp.ofLp u).1 = _; abel
    rw [WithLp.prod_inner_apply, hsub1, show (WithLp.ofLp (v - u)).2 = 0 from sub_self _,
      inner_zero_right, add_zero, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at htest
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (WithLp.ofLp (G u)).1])
  · let v : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 ((WithLp.ofLp u).1, y)
    have htest := hvi v hy
    rwa [WithLp.prod_inner_apply, show (WithLp.ofLp (v - u)).1 = 0 from sub_self _,
      inner_zero_right, zero_add] at htest
  · rw [WithLp.prod_inner_apply, h1, inner_zero_left, zero_add]; exact h2 (WithLp.ofLp v).2 hv

/-- Augmented KKT variational inequality map `F(y, μ; c, w, u)`. -/
private noncomputable def augKKTMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n d k k1 : ℕ} (g₀ : W × EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin d → W × EuclideanSpace ℝ (Fin n) → ℝ)
    (idx : Fin k → Fin d) (idx1 : Fin k1 → Fin d) (ρ₀ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)))
    (θ : EuclideanSpace ℝ (Fin n) × W × EuclideanSpace ℝ (Fin d)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :=
  WithLp.toLp 2
    (θ.1 + nlpGradY g₀ θ.2.1 (WithLp.ofLp z).1 +
        ∑ l : Fin k, (WithLp.ofLp z).2 l • nlpGradY (g (idx l)) θ.2.1 (WithLp.ofLp z).1 +
        ρ₀ • ∑ l1 : Fin k1,
          (g (idx1 l1) (θ.2.1, (WithLp.ofLp z).1) - θ.2.2 (idx1 l1)) •
            nlpGradY (g (idx1 l1)) θ.2.1 (WithLp.ofLp z).1,
      WithLp.toLp 2 (fun l : Fin k ↦ -(g (idx l) (θ.2.1, (WithLp.ofLp z).1) - θ.2.2 (idx l))))

private lemma contDiff_augKKTMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n d k k1 : ℕ} {g₀ : W × EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin d → W × EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₀ : ContDiff ℝ 2 g₀) (hg : ∀ i : Fin d, ContDiff ℝ 2 (g i))
    (idx : Fin k → Fin d) (idx1 : Fin k1 → Fin d) (ρ₀ : ℝ) :
    ContDiff ℝ 1 (fun p :
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) ×
        (EuclideanSpace ℝ (Fin n) × W × EuclideanSpace ℝ (Fin d)) ↦
      augKKTMap g₀ g idx idx1 ρ₀ p.1 p.2) := by
  let Z := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))
  let Θ := EuclideanSpace ℝ (Fin n) × W × EuclideanSpace ℝ (Fin d)
  have hz1 : ContDiff ℝ 1 (fun p : Z × Θ ↦ (WithLp.ofLp p.1).1) :=
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))).contDiff.comp
      contDiff_fst
  have hz2 : ContDiff ℝ 1 (fun p : Z × Θ ↦ (WithLp.ofLp p.1).2) :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))).contDiff.comp
      contDiff_fst
  have hc : ContDiff ℝ 1 (fun p : Z × Θ ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hw : ContDiff ℝ 1 (fun p : Z × Θ ↦ p.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hu : ContDiff ℝ 1 (fun p : Z × Θ ↦ p.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hwy : ContDiff ℝ 1 (fun p : Z × Θ ↦ (p.2.2.1, (WithLp.ofLp p.1).1)) := hw.prodMk hz1
  have hg0_grad : ContDiff ℝ 1 (fun p : Z × Θ ↦ nlpGradY g₀ p.2.2.1 (WithLp.ofLp p.1).1) :=
    (contDiff_nlpGradY hg₀).comp hwy
  have hgi_grad : ∀ i : Fin d,
      ContDiff ℝ 1 (fun p : Z × Θ ↦ nlpGradY (g i) p.2.2.1 (WithLp.ofLp p.1).1) :=
    fun i ↦ (contDiff_nlpGradY (hg i)).comp hwy
  have hgi_val : ∀ i : Fin d,
      ContDiff ℝ 1 (fun p : Z × Θ ↦ g i (p.2.2.1, (WithLp.ofLp p.1).1)) :=
    fun i ↦ ((hg i).of_le (by norm_num)).comp hwy
  have hu_coord : ∀ i : Fin d, ContDiff ℝ 1 (fun p : Z × Θ ↦ p.2.2.2 i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  have hz2_coord : ∀ l : Fin k, ContDiff ℝ 1 (fun p : Z × Θ ↦ (WithLp.ofLp p.1).2 l) :=
    fun l ↦ (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp hz2
  have hsum1 : ContDiff ℝ 1 (fun p : Z × Θ ↦
      ∑ l : Fin k, (WithLp.ofLp p.1).2 l • nlpGradY (g (idx l)) p.2.2.1 (WithLp.ofLp p.1).1) :=
    ContDiff.sum fun l _ ↦ (hz2_coord l).smul (hgi_grad (idx l))
  have hsum2 : ContDiff ℝ 1 (fun p : Z × Θ ↦
      ∑ l1 : Fin k1, (g (idx1 l1) (p.2.2.1, (WithLp.ofLp p.1).1) - p.2.2.2 (idx1 l1)) •
        nlpGradY (g (idx1 l1)) p.2.2.1 (WithLp.ofLp p.1).1) :=
    ContDiff.sum fun l1 _ ↦ ((hgi_val (idx1 l1)).sub (hu_coord (idx1 l1))).smul (hgi_grad (idx1 l1))
  have hF1 : ContDiff ℝ 1 (fun p : Z × Θ ↦
      p.2.1 + nlpGradY g₀ p.2.2.1 (WithLp.ofLp p.1).1 +
        ∑ l : Fin k, (WithLp.ofLp p.1).2 l • nlpGradY (g (idx l)) p.2.2.1 (WithLp.ofLp p.1).1 +
        ρ₀ • ∑ l1 : Fin k1,
          (g (idx1 l1) (p.2.2.1, (WithLp.ofLp p.1).1) - p.2.2.2 (idx1 l1)) •
            nlpGradY (g (idx1 l1)) p.2.2.1 (WithLp.ofLp p.1).1) :=
    ((hc.add hg0_grad).add hsum1).add (contDiff_const (c := ρ₀) |>.smul hsum2)
  have hF2 : ContDiff ℝ 1 (fun p : Z × Θ ↦
      WithLp.toLp 2 (fun l : Fin k ↦
        -(g (idx l) (p.2.2.1, (WithLp.ofLp p.1).1) - p.2.2.2 (idx l)))) := by
    have hcoord : ContDiff ℝ 1 (fun p : Z × Θ ↦ fun l : Fin k ↦
        -(g (idx l) (p.2.2.1, (WithLp.ofLp p.1).1) - p.2.2.2 (idx l))) :=
      contDiff_pi.mpr fun l ↦ ((hgi_val (idx l)).sub (hu_coord (idx l))).neg
    exact (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toContinuousLinearMap.contDiff.comp hcoord
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearMap.contDiff.comp (hF1.prodMk hF2)

private lemma hasFDerivAt_augKKTMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n d k k1 : ℕ} {g₀ : W × EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin d → W × EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₀ : ContDiff ℝ 2 g₀) (hg : ∀ i : Fin d, ContDiff ℝ 2 (g i))
    (idx : Fin k → Fin d) (idx1 : Fin k1 → Fin d) (ρ₀ : ℝ)
    {cBar yBar : EuclideanSpace ℝ (Fin n)} {wBar : W}
    {uBar lamBar : EuclideanSpace ℝ (Fin d)} {μBar : EuclideanSpace ℝ (Fin k)}
    (hsum_lam : ∀ y, ∑ l : Fin k, μBar l • nlpGradY (g (idx l)) wBar y =
      ∑ i : Fin d, lamBar i • nlpGradY (g i) wBar y)
    (hg1_eq : ∀ l1 : Fin k1, g (idx1 l1) (wBar, yBar) = uBar (idx1 l1))
    (Aaug : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin k) ℝ)
    (hAaug_eq : ∀ u : EuclideanSpace ℝ (Fin n),
      Aaug.toEuclideanLin u = nlpLagrangianHessY g₀ g wBar yBar lamBar u +
        ρ₀ • ∑ l1 : Fin k1, ⟪nlpGradY (g (idx1 l1)) wBar yBar, u⟫_ℝ •
          nlpGradY (g (idx1 l1)) wBar yBar)
    (hM_eq : ∀ v : EuclideanSpace ℝ (Fin k),
      M.toEuclideanLin v = ∑ l : Fin k, v l • nlpGradY (g (idx l)) wBar yBar)
    (hMt_eq : ∀ (u : EuclideanSpace ℝ (Fin n)) (l : Fin k),
      (Mᵀ.toEuclideanLin u) l = ⟪nlpGradY (g (idx l)) wBar yBar, u⟫_ℝ) :
    HasFDerivAt
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) ↦
        augKKTMap g₀ g idx idx1 ρ₀ z (cBar, wBar, uBar))
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearMap.comp
        (((Aaug.toEuclideanLin.toContinuousLinearMap.comp
              (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)))) +
            (M.toEuclideanLin.toContinuousLinearMap.comp
              (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))))).prod
          ((-Mᵀ.toEuclideanLin.toContinuousLinearMap).comp
            (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))))))
      (WithLp.toLp 2 (yBar, μBar)) := by
  let Z := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))
  let zBar : Z := WithLp.toLp 2 (yBar, μBar)
  have hfst : HasFDerivAt (fun z : Z ↦ (WithLp.ofLp z).1)
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) zBar :=
    (WithLp.fstL 2 ℝ _ _).hasFDerivAt
  have hsnd : HasFDerivAt (fun z : Z ↦ (WithLp.ofLp z).2)
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) zBar :=
    (WithLp.sndL 2 ℝ _ _).hasFDerivAt
  have hF1_deriv : HasFDerivAt
      (fun z : Z ↦ cBar + nlpGradY g₀ wBar (WithLp.ofLp z).1 +
        ∑ l : Fin k, (WithLp.ofLp z).2 l • nlpGradY (g (idx l)) wBar (WithLp.ofLp z).1 +
        ρ₀ • ∑ l1 : Fin k1,
          (g (idx1 l1) (wBar, (WithLp.ofLp z).1) - uBar (idx1 l1)) •
            nlpGradY (g (idx1 l1)) wBar (WithLp.ofLp z).1)
      (Aaug.toEuclideanLin.toContinuousLinearMap.comp
          (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) +
        M.toEuclideanLin.toContinuousLinearMap.comp
          (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)))) zBar := by
    have hF1_eq : (fun z : Z ↦ cBar + nlpGradY g₀ wBar (WithLp.ofLp z).1 +
        ∑ l : Fin k, (WithLp.ofLp z).2 l • nlpGradY (g (idx l)) wBar (WithLp.ofLp z).1 +
        ρ₀ • ∑ l1 : Fin k1,
          (g (idx1 l1) (wBar, (WithLp.ofLp z).1) - uBar (idx1 l1)) •
            nlpGradY (g (idx1 l1)) wBar (WithLp.ofLp z).1) = fun z : Z ↦
        (cBar + nlpGradY (fun p ↦ nlpLagrangian g₀ g p.1 p.2 lamBar) wBar (WithLp.ofLp z).1) +
        (∑ l : Fin k, ((WithLp.ofLp z).2 l - μBar l) •
          nlpGradY (g (idx l)) wBar (WithLp.ofLp z).1) +
        (ρ₀ • ∑ l1 : Fin k1,
          (g (idx1 l1) (wBar, (WithLp.ofLp z).1) - uBar (idx1 l1)) •
            nlpGradY (g (idx1 l1)) wBar (WithLp.ofLp z).1) := by
      funext z
      rw [nlpGradY_lagrangian_eq hg₀ hg, ← hsum_lam (WithLp.ofLp z).1]
      have hsub_sum : ∑ l : Fin k, ((WithLp.ofLp z).2 l - μBar l) •
          nlpGradY (g (idx l)) wBar (WithLp.ofLp z).1 =
          (∑ l : Fin k, (WithLp.ofLp z).2 l • nlpGradY (g (idx l)) wBar (WithLp.ofLp z).1) -
          ∑ l : Fin k, μBar l • nlpGradY (g (idx l)) wBar (WithLp.ofLp z).1 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ sub_smul _ _ _
      rw [hsub_sum]
      abel
    rw [hF1_eq]
    have hL_c2 : ContDiff ℝ 2 (fun p : W × EuclideanSpace ℝ (Fin n) ↦
        nlpLagrangian g₀ g p.1 p.2 lamBar) :=
      hg₀.add (ContDiff.sum fun i _ ↦ contDiff_const.mul (hg i))
    have hterm1 : HasFDerivAt
        (fun z : Z ↦
          cBar + nlpGradY (fun p ↦ nlpLagrangian g₀ g p.1 p.2 lamBar) wBar (WithLp.ofLp z).1)
        ((nlpLagrangianHessY g₀ g wBar yBar lamBar).comp (WithLp.fstL 2 ℝ _ _)) zBar := by
      have hd : DifferentiableAt ℝ
          (fun y ↦ nlpGradY (fun p ↦ nlpLagrangian g₀ g p.1 p.2 lamBar) wBar y) yBar :=
        (((contDiff_nlpGradY hL_c2).differentiable (by norm_num)).comp
          ((differentiable_const wBar).prodMk differentiable_id)) yBar
      have hd' : HasFDerivAt
          (fun y ↦ nlpGradY (fun p ↦ nlpLagrangian g₀ g p.1 p.2 lamBar) wBar y)
          (nlpLagrangianHessY g₀ g wBar yBar lamBar) (WithLp.ofLp zBar).1 := hd.hasFDerivAt
      exact (hd'.comp zBar hfst).const_add cBar
    have hterm2_each : ∀ l : Fin k, HasFDerivAt
        (fun z : Z ↦ ((WithLp.ofLp z).2 l - μBar l) •
          nlpGradY (g (idx l)) wBar (WithLp.ofLp z).1)
        (((EuclideanSpace.proj (𝕜 := ℝ) l).comp (WithLp.sndL 2 ℝ _ _)).smulRight
          (nlpGradY (g (idx l)) wBar yBar)) zBar := fun l ↦ by
      have hsc : HasFDerivAt (fun z : Z ↦ (WithLp.ofLp z).2 l - μBar l)
          ((EuclideanSpace.proj (𝕜 := ℝ) l).comp (WithLp.sndL 2 ℝ _ _)) zBar :=
        ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp zBar hsnd).sub_const (μBar l)
      have hvec_d : DifferentiableAt ℝ
          (fun z : Z ↦ nlpGradY (g (idx l)) wBar (WithLp.ofLp z).1) zBar :=
        (((contDiff_nlpGradY (hg (idx l))).differentiable (by norm_num)).comp
          ((differentiable_const wBar).prodMk
            (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))).differentiable))
          zBar
      have hsm := hsc.smul hvec_d.hasFDerivAt
      have hval0 : (WithLp.ofLp zBar).2 l - μBar l = 0 := sub_self _
      have hL0 : ((WithLp.ofLp zBar).2 l - μBar l) •
          fderiv ℝ (fun z : Z ↦ nlpGradY (g (idx l)) wBar (WithLp.ofLp z).1) zBar +
          ((EuclideanSpace.proj (𝕜 := ℝ) l).comp (WithLp.sndL 2 ℝ _ _)).smulRight
            (nlpGradY (g (idx l)) wBar (WithLp.ofLp zBar).1) =
          ((EuclideanSpace.proj (𝕜 := ℝ) l).comp (WithLp.sndL 2 ℝ _ _)).smulRight
            (nlpGradY (g (idx l)) wBar yBar) := by
        rw [hval0, zero_smul, zero_add]
      rwa [hL0] at hsm
    have hterm2 : HasFDerivAt
        (fun z : Z ↦ ∑ l : Fin k, ((WithLp.ofLp z).2 l - μBar l) •
          nlpGradY (g (idx l)) wBar (WithLp.ofLp z).1)
        (M.toEuclideanLin.toContinuousLinearMap.comp (WithLp.sndL 2 ℝ _ _)) zBar := by
      have hsum := HasFDerivAt.sum fun l (_ : l ∈ Finset.univ) ↦ hterm2_each l
      have hfeq : (∑ l : Fin k, fun z : Z ↦ ((WithLp.ofLp z).2 l - μBar l) •
          nlpGradY (g (idx l)) wBar (WithLp.ofLp z).1) = fun z : Z ↦
          ∑ l : Fin k, ((WithLp.ofLp z).2 l - μBar l) •
            nlpGradY (g (idx l)) wBar (WithLp.ofLp z).1 := by funext z; simp
      have hLeq : (∑ l : Fin k,
          ((EuclideanSpace.proj (𝕜 := ℝ) l).comp
            (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)))).smulRight
            (nlpGradY (g (idx l)) wBar yBar)) =
          M.toEuclideanLin.toContinuousLinearMap.comp
            (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) := by
        ext u; simp [hM_eq]
      rwa [hfeq, hLeq] at hsum
    have hterm3_each : ∀ l1 : Fin k1, HasFDerivAt
        (fun z : Z ↦ (g (idx1 l1) (wBar, (WithLp.ofLp z).1) - uBar (idx1 l1)) •
          nlpGradY (g (idx1 l1)) wBar (WithLp.ofLp z).1)
        ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
            (nlpGradY (g (idx1 l1)) wBar yBar)).comp (WithLp.fstL 2 ℝ _ _)).smulRight
          (nlpGradY (g (idx1 l1)) wBar yBar)) zBar := fun l1 ↦ by
      have hgd : DifferentiableAt ℝ (g (idx1 l1)) (wBar, yBar) :=
        ((hg (idx1 l1)).differentiable (by norm_num)) (wBar, yBar)
      have hsc : HasFDerivAt (fun z : Z ↦ g (idx1 l1) (wBar, (WithLp.ofLp z).1) - uBar (idx1 l1))
          (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
            (nlpGradY (g (idx1 l1)) wBar yBar)).comp (WithLp.fstL 2 ℝ _ _)) zBar :=
        ((hasFDerivAt_partial_y hgd).comp zBar hfst).sub_const (uBar (idx1 l1))
      have hvec_d : DifferentiableAt ℝ
          (fun z : Z ↦ nlpGradY (g (idx1 l1)) wBar (WithLp.ofLp z).1) zBar :=
        (((contDiff_nlpGradY (hg (idx1 l1))).differentiable (by norm_num)).comp
          ((differentiable_const wBar).prodMk
            (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))).differentiable))
          zBar
      have hsm := hsc.smul hvec_d.hasFDerivAt
      have hval0 : g (idx1 l1) (wBar, (WithLp.ofLp zBar).1) - uBar (idx1 l1) = 0 :=
        sub_eq_zero.mpr (hg1_eq l1)
      have hL0 : (g (idx1 l1) (wBar, (WithLp.ofLp zBar).1) - uBar (idx1 l1)) •
          fderiv ℝ (fun z : Z ↦ nlpGradY (g (idx1 l1)) wBar (WithLp.ofLp z).1) zBar +
          (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
              (nlpGradY (g (idx1 l1)) wBar yBar)).comp (WithLp.fstL 2 ℝ _ _)).smulRight
            (nlpGradY (g (idx1 l1)) wBar (WithLp.ofLp zBar).1) =
          (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
              (nlpGradY (g (idx1 l1)) wBar yBar)).comp (WithLp.fstL 2 ℝ _ _)).smulRight
            (nlpGradY (g (idx1 l1)) wBar yBar) := by
        rw [hval0, zero_smul, zero_add]
      rwa [hL0] at hsm
    have hterm3 : HasFDerivAt
        (fun z : Z ↦ ρ₀ • ∑ l1 : Fin k1,
          (g (idx1 l1) (wBar, (WithLp.ofLp z).1) - uBar (idx1 l1)) •
            nlpGradY (g (idx1 l1)) wBar (WithLp.ofLp z).1)
        (ρ₀ • ∑ l1 : Fin k1,
          (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
            (nlpGradY (g (idx1 l1)) wBar yBar)).comp (WithLp.fstL 2 ℝ _ _)).smulRight
            (nlpGradY (g (idx1 l1)) wBar yBar)) zBar := by
      have hsum := (HasFDerivAt.sum fun l1 (_ : l1 ∈ Finset.univ) ↦ hterm3_each l1).const_smul ρ₀
      have hfeq : (ρ₀ • ∑ l1 : Fin k1, fun z' : Z ↦
          (g (idx1 l1) (wBar, (WithLp.ofLp z').1) - uBar (idx1 l1)) •
            nlpGradY (g (idx1 l1)) wBar (WithLp.ofLp z').1) = fun z : Z ↦
          ρ₀ • ∑ l1 : Fin k1,
            (g (idx1 l1) (wBar, (WithLp.ofLp z).1) - uBar (idx1 l1)) •
              nlpGradY (g (idx1 l1)) wBar (WithLp.ofLp z).1 := by funext z; simp
      rwa [hfeq] at hsum
    have hsum123 := (hterm1.add hterm2).add hterm3
    have hLeq :
        ((nlpLagrangianHessY g₀ g wBar yBar lamBar).comp (WithLp.fstL 2 ℝ _ _) +
          M.toEuclideanLin.toContinuousLinearMap.comp (WithLp.sndL 2 ℝ _ _)) +
          ρ₀ • ∑ l1 : Fin k1,
            (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
              (nlpGradY (g (idx1 l1)) wBar yBar)).comp (WithLp.fstL 2 ℝ _ _)).smulRight
              (nlpGradY (g (idx1 l1)) wBar yBar) =
        Aaug.toEuclideanLin.toContinuousLinearMap.comp (WithLp.fstL 2 ℝ _ _) +
          M.toEuclideanLin.toContinuousLinearMap.comp (WithLp.sndL 2 ℝ _ _) := by
      ext1 u
      simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
        FunLike.coe_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply,
        ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
        LinearMap.coe_toContinuousLinearMap']
      have h1 : (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) u =
          (WithLp.ofLp u).1 := rfl
      have h2 : (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) u =
          (WithLp.ofLp u).2 := rfl
      rw [h1, h2, hAaug_eq]
      abel
    rwa [hLeq] at hsum123
  have hF2_deriv : HasFDerivAt
      (fun z : Z ↦ WithLp.toLp 2 (fun l : Fin k ↦
        -(g (idx l) (wBar, (WithLp.ofLp z).1) - uBar (idx l))))
      ((-Mᵀ.toEuclideanLin.toContinuousLinearMap).comp
        (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)))) zBar := by
    have hpi : HasFDerivAt
        (fun z : Z ↦ fun l : Fin k ↦ -(g (idx l) (wBar, (WithLp.ofLp z).1) - uBar (idx l)))
        (ContinuousLinearMap.pi fun l : Fin k ↦
          -(((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
            (nlpGradY (g (idx l)) wBar yBar)).comp (WithLp.fstL 2 ℝ _ _))) zBar :=
      hasFDerivAt_pi.mpr fun l ↦ by
        have hgd : DifferentiableAt ℝ (g (idx l)) (wBar, yBar) :=
          ((hg (idx l)).differentiable (by norm_num)) (wBar, yBar)
        exact (((hasFDerivAt_partial_y hgd).comp zBar hfst).sub_const (uBar (idx l))).neg
    have hcomp := (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp
      zBar hpi
    have hLeq :
        (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun l : Fin k ↦
            -(((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
              (nlpGradY (g (idx l)) wBar yBar)).comp (WithLp.fstL 2 ℝ _ _))) =
        (-Mᵀ.toEuclideanLin.toContinuousLinearMap).comp
          (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) := by
      ext u l
      simp [hMt_eq]
    rwa [hLeq] at hcomp
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearMap.hasFDerivAt.comp zBar
    (hF1_deriv.prodMk hF2_deriv)

lemma sum_equiv_finset {α β : Type*} [AddCommMonoid β]
    {S : Finset α} {k : ℕ} (e : Fin k ≃ ↥S) (f : α → β) :
    ∑ l : Fin k, f (e l).1 = ∑ i ∈ S, f i := by
  symm
  exact Finset.sum_bij (fun i hi ↦ e.symm ⟨i, hi⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective h))
    (fun l _ ↦ ⟨(e l).1, (e l).2, by simp⟩) (fun _ _ ↦ by simp)

private lemma sum_equiv_univ_of_eq_zero {α β : Type*} [Fintype α] [AddCommMonoid β]
    {S : Finset α} {k : ℕ} (e : Fin k ≃ ↥S) (f : α → β) (hf : ∀ i ∉ S, f i = 0) :
    ∑ l : Fin k, f (e l).1 = ∑ i : α, f i := by
  rw [sum_equiv_finset e f]
  exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ hf i hi

private noncomputable def liftFromFinset {d k : ℕ} {I12 : Finset (Fin d)} (e : Fin k ≃ ↥I12)
    (μ : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact WithLp.toLp 2 fun i ↦ if hi : i ∈ I12 then μ (e.symm ⟨i, hi⟩) else 0

private lemma liftFromFinset_apply_mem {d k : ℕ} {I12 : Finset (Fin d)} (e : Fin k ≃ ↥I12)
    (μ : EuclideanSpace ℝ (Fin k)) {i : Fin d} (hi : i ∈ I12) :
    liftFromFinset e μ i = μ (e.symm ⟨i, hi⟩) := by
  classical simp [liftFromFinset, hi]

private lemma liftFromFinset_apply_notMem {d k : ℕ} {I12 : Finset (Fin d)} (e : Fin k ≃ ↥I12)
    (μ : EuclideanSpace ℝ (Fin k)) {i : Fin d} (hi : i ∉ I12) :
    liftFromFinset e μ i = 0 := by
  classical simp [liftFromFinset, hi]

private lemma norm_sub_liftFromFinset {d k : ℕ} {I12 : Finset (Fin d)} (e : Fin k ≃ ↥I12)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin k)) :
    ‖liftFromFinset e μ₁ - liftFromFinset e μ₂‖ = ‖μ₁ - μ₂‖ := by
  have hsq : ‖liftFromFinset e μ₁ - liftFromFinset e μ₂‖ ^ 2 = ‖μ₁ - μ₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
    have hsum := sum_equiv_univ_of_eq_zero e
      (fun i ↦ (liftFromFinset e μ₁ i - liftFromFinset e μ₂ i) ^ 2)
      (fun i hi ↦ by
        rw [liftFromFinset_apply_notMem e μ₁ hi, liftFromFinset_apply_notMem e μ₂ hi]; norm_num)
    rw [← hsum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [liftFromFinset_apply_mem e μ₁ (e l).2, liftFromFinset_apply_mem e μ₂ (e l).2,
      Equiv.symm_apply_apply]
  nlinarith [norm_nonneg (liftFromFinset e μ₁ - liftFromFinset e μ₂), norm_nonneg (μ₁ - μ₂)]

private lemma norm_sub_restrict_le {d k : ℕ} {I12 : Finset (Fin d)} (e : Fin k ≃ ↥I12)
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 (fun l : Fin k ↦ lam₁ (e l).1) : EuclideanSpace ℝ (Fin k)) -
      WithLp.toLp 2 (fun l : Fin k ↦ lam₂ (e l).1)‖ ≤ ‖lam₁ - lam₂‖ := by
  have hsq : ‖(WithLp.toLp 2 (fun l : Fin k ↦ lam₁ (e l).1) : EuclideanSpace ℝ (Fin k)) -
      WithLp.toLp 2 (fun l : Fin k ↦ lam₂ (e l).1)‖ ^ 2 ≤ ‖lam₁ - lam₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
    have h1 : ∑ l : Fin k, (lam₁ (e l).1 - lam₂ (e l).1) ^ 2 =
        ∑ i ∈ I12, (lam₁ i - lam₂ i) ^ 2 := sum_equiv_finset e fun i ↦ (lam₁ i - lam₂ i) ^ 2
    rw [h1]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  nlinarith [norm_nonneg ((WithLp.toLp 2 (fun l : Fin k ↦ lam₁ (e l).1) :
      EuclideanSpace ℝ (Fin k)) - WithLp.toLp 2 (fun l : Fin k ↦ lam₂ (e l).1)),
    norm_nonneg (lam₁ - lam₂)]

lemma norm_ofLp_fst_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (u : WithLp 2 (E₁ × E₂)) : ‖(WithLp.ofLp u).1‖ ≤ ‖u‖ := by
  have hsq : ‖u‖ ^ 2 = ‖(WithLp.ofLp u).1‖ ^ 2 + ‖(WithLp.ofLp u).2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 u
  nlinarith [norm_nonneg u, norm_nonneg (WithLp.ofLp u).1, sq_nonneg ‖(WithLp.ofLp u).2‖]

lemma norm_ofLp_snd_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (u : WithLp 2 (E₁ × E₂)) : ‖(WithLp.ofLp u).2‖ ≤ ‖u‖ := by
  have hsq : ‖u‖ ^ 2 = ‖(WithLp.ofLp u).1‖ ^ 2 + ‖(WithLp.ofLp u).2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 u
  nlinarith [norm_nonneg u, norm_nonneg (WithLp.ofLp u).2, sq_nonneg ‖(WithLp.ofLp u).1‖]

private lemma exists_vi_sol_augKKTMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n d k k1 : ℕ} {r : ℕ} {g₀ : W × EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin d → W × EuclideanSpace ℝ (Fin n) → ℝ}
    {I1 I3 : Finset (Fin d)} {I12 : Finset (Fin d)} (e : Fin k ≃ ↥I12) (e1 : Fin k1 ≃ ↥I1)
    {ρ₀ lamInv : ℝ} {K_Z : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)))}
    {Llin : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))}
    {T₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))}
    {cBar yBar : EuclideanSpace ℝ (Fin n)} {wBar : W} {uBar : EuclideanSpace ℝ (Fin d)}
    {μBar : EuclideanSpace ℝ (Fin k)}
    (hg : ∀ i : Fin d, ContDiff ℝ 2 (g i))
    (hF_c1 : ContDiff ℝ 1 (fun p :
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) ×
      (EuclideanSpace ℝ (Fin n) × W × EuclideanSpace ℝ (Fin d)) ↦
      augKKTMap g₀ g (fun l ↦ (e l).1) (fun l1 ↦ (e1 l1).1) ρ₀ p.1 p.2))
    (hF_fderiv_bar : HasFDerivAt
      (fun z ↦ augKKTMap g₀ g (fun l ↦ (e l).1) (fun l1 ↦ (e1 l1).1) ρ₀ z (cBar, wBar, uBar))
      Llin (WithLp.toLp 2 (yBar, μBar)))
    (hlamInv : 0 < lamInv)
    (hT_lin : Optimization.IsLipschitzVIInverse K_Z Llin lamInv T₀)
    (h0_vi : GameTheory.IsVariationalInequalitySol K_Z
      (fun z ↦ augKKTMap g₀ g (fun l ↦ (e l).1) (fun l1 ↦ (e1 l1).1) ρ₀ z (cBar, wBar, uBar))
      (WithLp.toLp 2 (yBar, μBar)))
    (hpos_I1 : ∀ l : Fin k, r ≤ (e l).1.val → (e l).1 ∈ I1 → 0 < μBar l)
    (hlt_I3 : ∀ i ∈ I3, g i (wBar, yBar) < uBar i) :
    ∃ r_u > 0, ∃ r_θ > 0, ∃ δ > 0, δ ≤ r_θ ∧ ∃ L_z ≥ 0,
      ∃ zStar : (EuclideanSpace ℝ (Fin n) × W × EuclideanSpace ℝ (Fin d)) →
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)),
      zStar (cBar, wBar, uBar) = WithLp.toLp 2 (yBar, μBar) ∧
      (∀ z ∈ Metric.closedBall (WithLp.toLp 2 (yBar, μBar)) r_u,
        ∀ θ ∈ Metric.closedBall (cBar, wBar, uBar) r_θ,
          (∀ l : Fin k, r ≤ (e l).1.val → (e l).1 ∈ I1 → 0 < (WithLp.ofLp z).2 l) ∧
          ∀ i ∈ I3, g i (θ.2.1, (WithLp.ofLp z).1) < θ.2.2 i) ∧
      (∀ θ ∈ Metric.closedBall (cBar, wBar, uBar) δ,
        zStar θ ∈ Metric.closedBall (WithLp.toLp 2 (yBar, μBar)) r_u ∧
        GameTheory.IsVariationalInequalitySol K_Z
          (fun u ↦ augKKTMap g₀ g (fun l ↦ (e l).1) (fun l1 ↦ (e1 l1).1) ρ₀ u θ) (zStar θ)) ∧
      (∀ θ ∈ Metric.closedBall (cBar, wBar, uBar) δ,
        ∀ u ∈ Metric.closedBall (WithLp.toLp 2 (yBar, μBar)) r_u,
          GameTheory.IsVariationalInequalitySol K_Z
            (fun u' ↦ augKKTMap g₀ g (fun l ↦ (e l).1) (fun l1 ↦ (e1 l1).1) ρ₀ u' θ) u →
          u = zStar θ) ∧
      (∀ θ₁ ∈ Metric.closedBall (cBar, wBar, uBar) δ,
        ∀ θ₂ ∈ Metric.closedBall (cBar, wBar, uBar) δ,
          ‖zStar θ₁ - zStar θ₂‖ ≤ L_z * dist θ₁ θ₂) := by
  let Z := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))
  let Θ := EuclideanSpace ℝ (Fin n) × W × EuclideanSpace ℝ (Fin d)
  let zBar : Z := WithLp.toLp 2 (yBar, μBar)
  let θBar : Θ := (cBar, wBar, uBar)
  let F : Z → Θ → Z := augKKTMap g₀ g (fun l ↦ (e l).1) (fun l1 ↦ (e1 l1).1) ρ₀
  have hF_diff : Differentiable ℝ (fun p : Z × Θ ↦ F p.1 p.2) := hF_c1.differentiable (by norm_num)
  let inlZ : Z →L[ℝ] Z × Θ := ContinuousLinearMap.inl ℝ Z Θ
  let inrΘ : Θ →L[ℝ] Z × Θ := ContinuousLinearMap.inr ℝ Z Θ
  have hfz_eq : ∀ p : Z × Θ,
      fderiv ℝ (fun z ↦ F z p.2) p.1 = (fderiv ℝ (fun q : Z × Θ ↦ F q.1 q.2) p).comp inlZ :=
    fun p ↦ by
      have h1 : HasFDerivAt (fun z : Z ↦ (z, p.2)) inlZ p.1 :=
        (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
      have h2 := (hF_diff p).hasFDerivAt.comp p.1 h1
      exact h2.fderiv
  have hfθ_eq : ∀ p : Z × Θ,
      fderiv ℝ (fun θ ↦ F p.1 θ) p.2 = (fderiv ℝ (fun q : Z × Θ ↦ F q.1 q.2) p).comp inrΘ :=
    fun p ↦ by
      have h1 : HasFDerivAt (fun θ : Θ ↦ (p.1, θ)) inrΘ p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have h2 := (hF_diff p).hasFDerivAt.comp p.2 h1
      exact h2.fderiv
  have hfz_cont : Continuous (fun p : Z × Θ ↦ fderiv ℝ (fun z ↦ F z p.2) p.1) := by
    simp_rw [hfz_eq]
    exact ((ContinuousLinearMap.compL ℝ Z (Z × Θ) Z).flip inlZ).continuous.comp
      (hF_c1.continuous_fderiv (by norm_num))
  have hfθ_cont : Continuous (fun p : Z × Θ ↦ fderiv ℝ (fun θ ↦ F p.1 θ) p.2) := by
    simp_rw [hfθ_eq]
    exact ((ContinuousLinearMap.compL ℝ Θ (Z × Θ) Z).flip inrΘ).continuous.comp
      (hF_c1.continuous_fderiv (by norm_num))
  let κ : ℝ := 1 / (2 * lamInv)
  have hκ_pos : 0 < κ := by positivity
  have hlamκ : lamInv * κ < 1 := by dsimp [κ]; field_simp [hlamInv.ne']; norm_num
  have hfz_bar : fderiv ℝ (fun z ↦ F z θBar) zBar = Llin := hF_fderiv_bar.fderiv
  have hnear_rem : ∀ᶠ p : Z × Θ in 𝓝 (zBar, θBar),
      ‖fderiv ℝ (fun z ↦ F z p.2) p.1 - Llin‖ < κ :=
    ((hfz_cont.continuousAt.sub continuousAt_const).norm).eventually
      (gt_mem_nhds (by simpa [hfz_bar] using hκ_pos))
  let L_θ : ℝ := ‖fderiv ℝ (fun θ ↦ F zBar θ) θBar‖ + 1
  have hLθ_nn : 0 ≤ L_θ := by positivity
  have hnear_θ : ∀ᶠ p : Z × Θ in 𝓝 (zBar, θBar), ‖fderiv ℝ (fun θ ↦ F p.1 θ) p.2‖ < L_θ :=
    (hfθ_cont.continuousAt.norm).eventually (gt_mem_nhds (by dsimp [L_θ]; linarith))
  have hstrict_I1 : ∀ᶠ p : Z × Θ in 𝓝 (zBar, θBar),
      ∀ l : Fin k, r ≤ (e l).1.val → (e l).1 ∈ I1 → 0 < (WithLp.ofLp p.1).2 l := by
    rw [Filter.eventually_all]
    intro l
    by_cases hcond : r ≤ (e l).1.val ∧ (e l).1 ∈ I1
    · have hcont : ContinuousAt (fun p : Z × Θ ↦ (WithLp.ofLp p.1).2 l) (zBar, θBar) :=
        (((PiLp.continuous_apply 2 _ l).comp
          (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))).continuous).comp
          continuous_fst).continuousAt
      filter_upwards [hcont.eventually (lt_mem_nhds (hpos_I1 l hcond.1 hcond.2))] with p hp _ _
      exact hp
    · exact Filter.Eventually.of_forall fun _ h1 h2 ↦ False.elim (hcond ⟨h1, h2⟩)
  have hstrict_I3 : ∀ᶠ p : Z × Θ in 𝓝 (zBar, θBar),
      ∀ i ∈ I3, g i (p.2.2.1, (WithLp.ofLp p.1).1) < p.2.2.2 i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i ∈ I3
    · have hcont : ContinuousAt
          (fun p : Z × Θ ↦ p.2.2.2 i - g i (p.2.2.1, (WithLp.ofLp p.1).1)) (zBar, θBar) :=
        (((PiLp.continuous_apply 2 _ i).comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd))).sub
          (((hg i).continuous).comp
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
              ((WithLp.fstL 2 ℝ _ _).continuous.comp continuous_fst)))).continuousAt
      filter_upwards [hcont.eventually (lt_mem_nhds (sub_pos.mpr (hlt_I3 i hi)))] with p hp _
      linarith
    · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hi h)
  have hall := ((hnear_rem.and hnear_θ).and (hstrict_I1.and hstrict_I3))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hall
  obtain ⟨P_z, hPz, P_θ, hPθ, hPQ⟩ := hall
  obtain ⟨r_u0, hr_u0, hBu⟩ := Metric.mem_nhds_iff.mp hPz
  obtain ⟨r_θ0, hr_θ0, hBθ⟩ := Metric.mem_nhds_iff.mp hPθ
  let r_u : ℝ := r_u0 / 2
  let r_θ : ℝ := r_θ0 / 2
  have hru_pos : 0 < r_u := half_pos hr_u0
  have hrθ_pos : 0 < r_θ := half_pos hr_θ0
  have hball_ok : ∀ z ∈ Metric.closedBall zBar r_u, ∀ θ ∈ Metric.closedBall θBar r_θ,
      (‖fderiv ℝ (fun z' ↦ F z' θ) z - Llin‖ < κ ∧ ‖fderiv ℝ (fun θ' ↦ F z θ') θ‖ < L_θ) ∧
      ((∀ l : Fin k, r ≤ (e l).1.val → (e l).1 ∈ I1 → 0 < (WithLp.ofLp z).2 l) ∧
        ∀ i ∈ I3, g i (θ.2.1, (WithLp.ofLp z).1) < θ.2.2 i) := fun z hz θ hθ ↦
    hPQ (hBu (Metric.closedBall_subset_ball (by dsimp [r_u]; linarith) hz))
      (hBθ (Metric.closedBall_subset_ball (by dsimp [r_θ]; linarith) hθ))
  have hrem_lip : ∀ θ ∈ Metric.closedBall θBar r_θ,
      ∀ z₁ ∈ Metric.closedBall zBar r_u, ∀ z₂ ∈ Metric.closedBall zBar r_u,
        ‖(F z₁ θ - Llin z₁) - (F z₂ θ - Llin z₂)‖ ≤ κ * ‖z₁ - z₂‖ := by
    intro θ hθ z₁ hz₁ z₂ hz₂
    let g_rem : Z → Z := fun z' ↦ F z' θ - Llin z'
    have hdiff_F : ∀ z : Z, DifferentiableAt ℝ (fun z' : Z ↦ F z' θ) z := fun z ↦ by
      have h1 : HasFDerivAt (fun z' : Z ↦ (z', θ)) inlZ z :=
        (hasFDerivAt_id z).prodMk (hasFDerivAt_const θ z)
      exact ((hF_diff (z, θ)).hasFDerivAt.comp z h1).differentiableAt
    have hdiff_on : ∀ z ∈ Metric.closedBall zBar r_u, DifferentiableAt ℝ g_rem z := fun z _ ↦
      (hdiff_F z).sub Llin.differentiableAt
    have hbound : ∀ z ∈ Metric.closedBall zBar r_u, ‖fderiv ℝ g_rem z‖ ≤ κ := fun z hz ↦ by
      have hfd : fderiv ℝ g_rem z = fderiv ℝ (fun z' : Z ↦ F z' θ) z - Llin :=
        ((hdiff_F z).hasFDerivAt.sub Llin.hasFDerivAt).fderiv
      rw [hfd]
      exact (hball_ok z hz θ hθ).1.1.le
    have hmvt := (convex_closedBall zBar r_u).norm_image_sub_le_of_norm_fderiv_le
      (f := g_rem) hdiff_on hbound hz₂ hz₁
    exact hmvt
  have hFθ_lip : ∀ z ∈ Metric.closedBall zBar r_u,
      ∀ θ₁ ∈ Metric.closedBall θBar r_θ, ∀ θ₂ ∈ Metric.closedBall θBar r_θ,
        ‖F z θ₁ - F z θ₂‖ ≤ L_θ * dist θ₁ θ₂ := by
    intro z hz θ₁ hθ₁ θ₂ hθ₂
    have hdiff_on : ∀ θ ∈ Metric.closedBall θBar r_θ, DifferentiableAt ℝ (fun θ' : Θ ↦ F z θ') θ :=
      fun θ _ ↦ by
        have h1 : HasFDerivAt (fun θ' : Θ ↦ (z, θ')) inrΘ θ :=
          (hasFDerivAt_const z θ).prodMk (hasFDerivAt_id θ)
        exact ((hF_diff (z, θ)).hasFDerivAt.comp θ h1).differentiableAt
    have hbound : ∀ θ ∈ Metric.closedBall θBar r_θ, ‖fderiv ℝ (fun θ' : Θ ↦ F z θ') θ‖ ≤ L_θ :=
      fun θ hθ ↦ (hball_ok z hz θ hθ).1.2.le
    have hmvt := (convex_closedBall θBar r_θ).norm_image_sub_le_of_norm_fderiv_le
      hdiff_on hbound hθ₂ hθ₁
    rw [dist_eq_norm]
    exact hmvt
  obtain ⟨δ, hδ_pos, hδ_le, zStar, hzStar_bar, hzStar_spec, hzStar_uniq, -, hzStar_lip⟩ :=
    Optimization.exists_implicit_vi_sol_of_strongRegularity hru_pos hrθ_pos hlamInv hκ_pos.le
      hlamκ hLθ_nn h0_vi hT_lin hrem_lip hFθ_lip
  exact ⟨r_u, hru_pos, r_θ, hrθ_pos, δ, hδ_pos, hδ_le, lamInv * L_θ / (1 - lamInv * κ),
    div_nonneg (mul_nonneg hlamInv.le hLθ_nn) (sub_nonneg.mpr hlamκ.le),
    zStar, hzStar_bar, fun z hz θ hθ ↦ (hball_ok z hz θ hθ).2, hzStar_spec, hzStar_uniq,
    hzStar_lip⟩

/-- Parametric nonlinear programming strong regularity (Dontchev–Rockafellar 1996): under linear
independence of the active constraint gradients on `I₁ ∪ I₂` and strict positivity of the
Lagrangian `yy`-Hessian on nonzero vectors orthogonal to `∇_y g_i` (`i ∈ I₁`), the KKT solution
mapping `(c, w, u) ↦ (y, λ)` is locally single-valued and Lipschitz around
`(cBar, wBar, uBar, yBar, lamBar)`. -/
theorem lemma_lp_regular {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n d : ℕ}
    (r : ℕ) {g₀ : W × EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin d → W × EuclideanSpace ℝ (Fin n) → ℝ}
    {cBar yBar : EuclideanSpace ℝ (Fin n)} {wBar : W} {uBar lamBar : EuclideanSpace ℝ (Fin d)}
    (hg₀ : ContDiff ℝ 2 g₀) (hg : ∀ i : Fin d, ContDiff ℝ 2 (g i))
    (hkkt : IsNLPKKTPoint r g₀ g cBar wBar uBar yBar lamBar)
    (hlicq : LinearIndependent ℝ
      (fun i : ↥(nlpActiveI1 r g wBar uBar yBar lamBar ∪ nlpActiveI2 r g wBar uBar yBar lamBar) ↦
        nlpGradY (g i.1) wBar yBar))
    (hsosc : ∀ y' : EuclideanSpace ℝ (Fin n), y' ≠ 0 →
      (∀ i ∈ nlpActiveI1 r g wBar uBar yBar lamBar, ⟪y', nlpGradY (g i) wBar yBar⟫_ℝ = 0) →
      0 < ⟪y', nlpLagrangianHessY g₀ g wBar yBar lamBar y'⟫_ℝ) :
    ∃ δ > 0, ∃ r_z > 0, ∃ L_lip ≥ 0,
      ∃ sol : (EuclideanSpace ℝ (Fin n) × W × EuclideanSpace ℝ (Fin d)) →
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d),
        sol (cBar, wBar, uBar) = (yBar, lamBar) ∧
        (∀ θ ∈ Metric.closedBall (cBar, wBar, uBar) δ,
          (sol θ).1 ∈ Metric.closedBall yBar r_z ∧
          (sol θ).2 ∈ Metric.closedBall lamBar r_z ∧
          IsNLPKKTPoint r g₀ g θ.1 θ.2.1 θ.2.2 (sol θ).1 (sol θ).2) ∧
        (∀ θ ∈ Metric.closedBall (cBar, wBar, uBar) δ,
          ∀ y ∈ Metric.closedBall yBar r_z, ∀ lam ∈ Metric.closedBall lamBar r_z,
            IsNLPKKTPoint r g₀ g θ.1 θ.2.1 θ.2.2 y lam → (y, lam) = sol θ) ∧
        (∀ θ₁ ∈ Metric.closedBall (cBar, wBar, uBar) δ,
          ∀ θ₂ ∈ Metric.closedBall (cBar, wBar, uBar) δ,
            dist (sol θ₁) (sol θ₂) ≤ L_lip * dist θ₁ θ₂) := by
  classical
  let I1 := nlpActiveI1 r g wBar uBar yBar lamBar
  let I2 := nlpActiveI2 r g wBar uBar yBar lamBar
  let I3 := nlpActiveI3 r g wBar uBar yBar lamBar
  let I12 := I1 ∪ I2
  have hdisj12 : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [I1, I2, nlpActiveI1, nlpActiveI2, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi1 hi2
    rcases hi1 with hir | ⟨_, _, hpos⟩
    · exact not_le_of_gt hir hi2.1
    · exact hpos.ne' hi2.2.2
  have hpart : ∀ i : Fin d, i ∈ I12 ↔ i ∉ I3 := fun i ↦ by
    simp only [I12, I1, I2, I3, nlpActiveI1, nlpActiveI2, nlpActiveI3, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hir : i.val < r
    · exact ⟨fun _ h3 ↦ (not_le_of_gt hir) h3.1, fun _ ↦ Or.inl (Or.inl hir)⟩
    · have hle : r ≤ i.val := le_of_not_gt hir
      obtain ⟨hgu, hlam0, hcs⟩ := hkkt.2.2 i hle
      rcases hgu.lt_or_eq with hlt | heq
      · have hl0 : lamBar i = 0 := (mul_eq_zero.mp hcs).resolve_right (sub_ne_zero.mpr hlt.ne)
        exact ⟨fun h12 _ ↦ by
            rcases h12 with (h1 | ⟨_, heq, _⟩) | ⟨_, heq, _⟩
            · exact hir h1
            · exact hlt.ne heq
            · exact hlt.ne heq,
          fun h3 ↦ False.elim (h3 ⟨hle, hlt, hl0⟩)⟩
      · rcases hlam0.eq_or_lt with hl0 | hpos
        · exact ⟨fun _ ⟨_, hlt, _⟩ ↦ hlt.ne heq, fun _ ↦ Or.inr ⟨hle, heq, hl0.symm⟩⟩
        · exact ⟨fun _ ⟨_, hlt, _⟩ ↦ hlt.ne heq, fun _ ↦ Or.inl (Or.inr ⟨hle, heq, hpos⟩)⟩
  let k := I12.card
  let e : Fin k ≃ ↥I12 := I12.equivFin.symm
  let k1 := I1.card
  let e1 : Fin k1 ≃ ↥I1 := I1.equivFin.symm
  let Hclm := nlpLagrangianHessY g₀ g wBar yBar lamBar
  let Hmat : Matrix (Fin n) (Fin n) ℝ := Matrix.toEuclideanLin.symm Hclm.toLinearMap
  have hHmat : ∀ x : EuclideanSpace ℝ (Fin n), Hmat.toEuclideanLin x = Hclm x :=
    fun x ↦ by simp [Hmat]
  let M1 : Matrix (Fin n) (Fin k1) ℝ :=
    Matrix.of fun j l ↦ (nlpGradY (g (e1 l).1) wBar yBar).ofLp j
  have hM1_mul : ∀ (y' : EuclideanSpace ℝ (Fin n)) (l : Fin k1),
      (M1ᵀ *ᵥ y'.ofLp) l = ⟪y', nlpGradY (g (e1 l).1) wBar yBar⟫_ℝ := fun y' l ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [M1, Matrix.mulVec, dotProduct, mul_comm]
  have hM1_quad : ∀ y' : EuclideanSpace ℝ (Fin n),
      (M1 * M1ᵀ).toEuclideanLin y' =
        ∑ l : Fin k1, ⟪nlpGradY (g (e1 l).1) wBar yBar, y'⟫_ℝ •
          nlpGradY (g (e1 l).1) wBar yBar := fun y' ↦ by
    ext j
    simp only [Matrix.toLpLin_apply, ← Matrix.mulVec_mulVec, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hM1_mul y' l, real_inner_comm, mul_comm]; rfl
  have hDebreu : ∀ v : Fin n → ℝ, v ≠ 0 → M1ᵀ *ᵥ v = 0 → 0 < v ⬝ᵥ (Hmat *ᵥ v) := by
    intro v hv hker
    let xd : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hxd_ne : xd ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
    have horth : ∀ i ∈ I1, ⟪xd, nlpGradY (g i) wBar yBar⟫_ℝ = 0 := fun i hi ↦ by
      have hl := congrFun hker (e1.symm ⟨i, hi⟩)
      rw [hM1_mul xd] at hl; simpa using hl
    have hpos := hsosc xd hxd_ne horth
    rwa [← hHmat xd, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hpos
  obtain ⟨ρ₀, hρ₀, γ, hγ, hcoerc⟩ :=
    Optimization.exists_inner_lower_bound_add_smul_mul_transpose_of_pos_on_ker hDebreu
  let Aaug : Matrix (Fin n) (Fin n) ℝ := Hmat + ρ₀ • (M1 * M1ᵀ)
  have hAaug : ∀ x : EuclideanSpace ℝ (Fin n), γ * ‖x‖ ^ 2 ≤ ⟪Aaug.toEuclideanLin x, x⟫_ℝ :=
    fun x ↦ by rw [real_inner_comm]; exact hcoerc ρ₀ le_rfl x
  let M : Matrix (Fin n) (Fin k) ℝ :=
    Matrix.of fun j l ↦ (nlpGradY (g (e l).1) wBar yBar).ofLp j
  have hM_apply : ∀ v : EuclideanSpace ℝ (Fin k),
      M.toEuclideanLin v = ∑ l : Fin k, v l • nlpGradY (g (e l).1) wBar yBar := fun v ↦ by
    ext j; simp [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hMt_apply : ∀ (x : EuclideanSpace ℝ (Fin n)) (l : Fin k),
      (Mᵀ.toEuclideanLin x) l = ⟪nlpGradY (g (e l).1) wBar yBar, x⟫_ℝ := fun x l ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hMinj : Function.Injective M.mulVec := by
    intro v₁ v₂ hv
    have hsub : M.toEuclideanLin (WithLp.toLp 2 (v₁ - v₂)) = 0 := by
      apply WithLp.ofLp_injective 2
      simpa [Matrix.toLpLin_apply, Matrix.mulVec_sub, sub_eq_zero] using hv
    rw [hM_apply] at hsub
    have h0 := (Fintype.linearIndependent_iff.mp (hlicq.comp e e.injective))
      (fun l ↦ v₁ l - v₂ l) hsub
    ext l; exact sub_eq_zero.mp (h0 l)
  let S : Set (EuclideanSpace ℝ (Fin k)) := {μ | ∀ l : Fin k, (e l).1 ∈ I2 → 0 ≤ μ l}
  have hSne : S.Nonempty := ⟨0, fun _ _ ↦ le_rfl⟩
  have hSclosed : IsClosed S := by
    have hEq : S = ⋂ (l : Fin k) (_ : (e l).1 ∈ I2),
        {μ : EuclideanSpace ℝ (Fin k) | 0 ≤ μ l} := by ext μ; simp [S]
    rw [hEq]
    exact isClosed_iInter fun l ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 _ l)
  have hSconv : Convex ℝ S := fun μ₁ h₁ μ₂ h₂ a b ha hb _ l hl ↦
    add_nonneg (mul_nonneg ha (h₁ l hl)) (mul_nonneg hb (h₂ l hl))
  obtain ⟨lamInv, hlamInv, T₀, hT₀⟩ :=
    Optimization.exists_lipschitz_inverse_kkt_linearization hSne hSclosed hSconv Aaug M 0 hγ hAaug
      hMinj
  let Z := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))
  let K_Z : Set Z := WithLp.ofLp ⁻¹' (Set.univ ×ˢ S)
  let μBar : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun l ↦ lamBar (e l).1)
  let zBar : Z := WithLp.toLp 2 (yBar, μBar)
  let F := augKKTMap g₀ g (fun l ↦ (e l).1) (fun l1 ↦ (e1 l1).1) ρ₀
  let Llin : Z →L[ℝ] Z :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearMap.comp
      (((Aaug.toEuclideanLin.toContinuousLinearMap.comp
            (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)))) +
          (M.toEuclideanLin.toContinuousLinearMap.comp
            (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))))).prod
        ((-Mᵀ.toEuclideanLin.toContinuousLinearMap).comp
          (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)))))
  have hT_lin : Optimization.IsLipschitzVIInverse K_Z Llin lamInv T₀ := by
    have hfun : (fun u : Z ↦ WithLp.toLp 2 (Aaug.toEuclideanLin (WithLp.ofLp u).1 +
          M.toEuclideanLin (WithLp.ofLp u).2,
          -Mᵀ.toEuclideanLin (WithLp.ofLp u).1 + (0 : ℝ) ^ 2 • (WithLp.ofLp u).2)) = ⇑Llin := by
      funext u; apply WithLp.ofLp_injective 2
      exact Prod.ext rfl (by simp [Llin]; rfl)
    rwa [hfun] at hT₀
  have hg_eq_u_I12 : ∀ i ∈ I12, g i (wBar, yBar) = uBar i := fun i hi ↦ by
    simp only [I12, I1, I2, nlpActiveI1, nlpActiveI2, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi
    rcases hi with (hir | ⟨_, heq, _⟩) | ⟨_, heq, _⟩
    · exact hkkt.2.1 i hir
    · exact heq
    · exact heq
  have hg_eq_u_I1 : ∀ i ∈ I1, g i (wBar, yBar) = uBar i :=
    fun i hi ↦ hg_eq_u_I12 i (Finset.mem_union_left I2 hi)
  have hlamBar_I3 : ∀ i ∈ I3, lamBar i = 0 := fun i hi ↦ by
    simp only [I3, nlpActiveI3, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.2.2
  have hsum_lam_eq : ∀ y, ∑ l : Fin k, μBar l • nlpGradY (g (e l).1) wBar y =
      ∑ i : Fin d, lamBar i • nlpGradY (g i) wBar y := fun y ↦
    sum_equiv_univ_of_eq_zero e (fun i ↦ lamBar i • nlpGradY (g i) wBar y) fun i hi ↦ by
      rw [hlamBar_I3 i (by by_contra h; exact hi ((hpart i).mpr h)), zero_smul]
  have hAaug_eq : ∀ u : EuclideanSpace ℝ (Fin n),
      Aaug.toEuclideanLin u = nlpLagrangianHessY g₀ g wBar yBar lamBar u +
        ρ₀ • ∑ l1 : Fin k1, ⟪nlpGradY (g (e1 l1).1) wBar yBar, u⟫_ℝ •
          nlpGradY (g (e1 l1).1) wBar yBar := fun u ↦ by
    have hsplit : Aaug.toEuclideanLin u =
        Hmat.toEuclideanLin u + ρ₀ • (M1 * M1ᵀ).toEuclideanLin u := by
      dsimp only [Aaug]
      rw [map_add Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin]; rfl
    rw [hsplit, hHmat, hM1_quad]
  have hF_fderiv_bar : HasFDerivAt (fun z : Z ↦ F z (cBar, wBar, uBar)) Llin zBar :=
    hasFDerivAt_augKKTMap hg₀ hg (fun l ↦ (e l).1) (fun l1 ↦ (e1 l1).1) ρ₀ hsum_lam_eq
      (fun l1 ↦ hg_eq_u_I1 (e1 l1).1 (e1 l1).2) Aaug M hAaug_eq hM_apply hMt_apply
  have hF_bar_zero : F zBar (cBar, wBar, uBar) = 0 := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change cBar + nlpGradY g₀ wBar yBar +
          ∑ l : Fin k, μBar l • nlpGradY (g (e l).1) wBar yBar +
          ρ₀ • ∑ l1 : Fin k1, (g (e1 l1).1 (wBar, yBar) - uBar (e1 l1).1) •
            nlpGradY (g (e1 l1).1) wBar yBar = 0
      have hpen : ∑ l1 : Fin k1, (g (e1 l1).1 (wBar, yBar) - uBar (e1 l1).1) •
          nlpGradY (g (e1 l1).1) wBar yBar = 0 :=
        Finset.sum_eq_zero fun l1 _ ↦ by rw [hg_eq_u_I1 (e1 l1).1 (e1 l1).2, sub_self, zero_smul]
      rw [hsum_lam_eq, hpen, smul_zero, add_zero]; exact hkkt.1
    · apply WithLp.ofLp_injective 2; ext l
      change -(g (e l).1 (wBar, yBar) - uBar (e l).1) = 0
      rw [hg_eq_u_I12 (e l).1 (e l).2, sub_self, neg_zero]
  have h0_vi : GameTheory.IsVariationalInequalitySol K_Z (fun z ↦ F z (cBar, wBar, uBar)) zBar := by
    rw [GameTheory.isVariationalInequalitySol_iff]
    refine ⟨⟨Set.mem_univ _, fun l hl ↦ ?_⟩, fun _ _ ↦ by rw [hF_bar_zero, inner_zero_left]⟩
    simp only [I2, nlpActiveI2, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact hl.2.2.ge
  obtain ⟨r_u, hru_pos, r_θ, hrθ_pos, δ, hδ_pos, hδ_le, L_z, hLz_nn, zStar, hzStar_bar,
      hball_ok, hzStar_spec, hzStar_uniq, hzStar_lip⟩ :=
    exists_vi_sol_augKKTMap (r := r) (I3 := I3) e e1 hg
      (contDiff_augKKTMap hg₀ hg (fun l ↦ (e l).1) (fun l1 ↦ (e1 l1).1) ρ₀)
      hF_fderiv_bar hlamInv hT_lin h0_vi
      (fun l hle hi1 ↦ by
        simp only [I1, nlpActiveI1, Finset.mem_filter, Finset.mem_univ, true_and] at hi1
        rcases hi1 with hir | ⟨_, _, hpos⟩
        · exact absurd hir (not_lt_of_ge hle)
        · exact hpos)
      (fun i hi3 ↦ by
        simp only [I3, nlpActiveI3, Finset.mem_filter, Finset.mem_univ, true_and] at hi3
        exact hi3.2.1)
  have hlift_bar : liftFromFinset e μBar = lamBar := by
    apply WithLp.ofLp_injective 2; ext i
    by_cases hi : i ∈ I12
    · rw [liftFromFinset_apply_mem e μBar hi]; simp [μBar]
    · rw [liftFromFinset_apply_notMem e μBar hi]
      exact (hlamBar_I3 i (by by_contra h; exact hi ((hpart i).mpr h))).symm
  have hvi_to_kkt : ∀ θ ∈ Metric.closedBall (cBar, wBar, uBar) r_θ,
      ∀ z ∈ Metric.closedBall zBar r_u,
      GameTheory.IsVariationalInequalitySol K_Z (fun z' ↦ F z' θ) z →
      IsNLPKKTPoint r g₀ g θ.1 θ.2.1 θ.2.2 (WithLp.ofLp z).1
        (liftFromFinset e (WithLp.ofLp z).2) := by
    intro θ hθ z hz hvi
    set y := (WithLp.ofLp z).1
    set μ := (WithLp.ofLp z).2
    have hok := hball_ok z hz θ hθ
    rw [isVariationalInequalitySol_prod_univ_iff'] at hvi
    obtain ⟨hI2_cond, hI1_cond⟩ :=
      (isVariationalInequalitySol_cone_iff (fun l ↦ (e l).1 ∈ I2)).mp hvi.2
    have hg_I1_eq : ∀ l1 : Fin k1, g (e1 l1).1 (θ.2.1, y) = θ.2.2 (e1 l1).1 := fun l1 ↦ by
      let l : Fin k := e.symm ⟨(e1 l1).1, Finset.mem_union_left I2 (e1 l1).2⟩
      have hel : (e l).1 = (e1 l1).1 := by simp [l]
      have h0 := hI1_cond l (hel ▸ Finset.disjoint_left.mp hdisj12 (e1 l1).2)
      change -(g (e l).1 (θ.2.1, y) - θ.2.2 (e l).1) = 0 at h0
      rw [hel] at h0; linarith
    have hstat : θ.1 + nlpGradY g₀ θ.2.1 y +
        ∑ i : Fin d, liftFromFinset e μ i • nlpGradY (g i) θ.2.1 y = 0 := by
      have hpen : ∑ l1 : Fin k1, (g (e1 l1).1 (θ.2.1, y) - θ.2.2 (e1 l1).1) •
          nlpGradY (g (e1 l1).1) θ.2.1 y = 0 :=
        Finset.sum_eq_zero fun l1 _ ↦ by rw [hg_I1_eq l1, sub_self, zero_smul]
      have hsum_lift : ∑ l : Fin k, μ l • nlpGradY (g (e l).1) θ.2.1 y =
          ∑ i : Fin d, liftFromFinset e μ i • nlpGradY (g i) θ.2.1 y := by
        rw [← sum_equiv_univ_of_eq_zero e
          (fun i ↦ liftFromFinset e μ i • nlpGradY (g i) θ.2.1 y)
          (fun i hi ↦ by rw [liftFromFinset_apply_notMem e μ hi, zero_smul])]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [liftFromFinset_apply_mem e μ (e l).2, Equiv.symm_apply_apply]
      rw [← hsum_lift]
      have h1 : θ.1 + nlpGradY g₀ θ.2.1 y + ∑ l : Fin k, μ l • nlpGradY (g (e l).1) θ.2.1 y +
          ρ₀ • ∑ l1 : Fin k1, (g (e1 l1).1 (θ.2.1, y) - θ.2.2 (e1 l1).1) •
            nlpGradY (g (e1 l1).1) θ.2.1 y = 0 := hvi.1
      rwa [hpen, smul_zero, add_zero] at h1
    refine ⟨hstat, fun i hir ↦ ?_, fun i hir ↦ ?_⟩
    · have hi1 : i ∈ I1 := by simp [I1, nlpActiveI1, hir]
      simpa using hg_I1_eq (e1.symm ⟨i, hi1⟩)
    · by_cases hi12 : i ∈ I12
      · let l : Fin k := e.symm ⟨i, hi12⟩
        have hel : (e l).1 = i := by simp [l]
        rw [liftFromFinset_apply_mem e μ hi12]
        by_cases hi2 : i ∈ I2
        · obtain ⟨hμ0, hv0, hcs⟩ := hI2_cond l (hel.symm ▸ hi2)
          change 0 ≤ -(g (e l).1 (θ.2.1, y) - θ.2.2 (e l).1) at hv0
          change μ l * -(g (e l).1 (θ.2.1, y) - θ.2.2 (e l).1) = 0 at hcs
          rw [hel] at hv0 hcs
          exact ⟨by linarith, hμ0, by linarith⟩
        · have hi1 : i ∈ I1 := (Finset.mem_union.mp hi12).resolve_right hi2
          have heq : g i (θ.2.1, y) = θ.2.2 i := by simpa using hg_I1_eq (e1.symm ⟨i, hi1⟩)
          have hpos : 0 < μ l := hok.1 l (hel ▸ hir) (hel ▸ hi1)
          exact ⟨heq.le, hpos.le, by rw [heq, sub_self, mul_zero]⟩
      · have hlt : g i (θ.2.1, y) < θ.2.2 i :=
          hok.2 i (by by_contra h; exact hi12 ((hpart i).mpr h))
        rw [liftFromFinset_apply_notMem e μ hi12]
        exact ⟨hlt.le, le_rfl, zero_mul _⟩
  have hkkt_to_vi : ∀ θ ∈ Metric.closedBall (cBar, wBar, uBar) r_θ,
      ∀ y : EuclideanSpace ℝ (Fin n), ∀ lam : EuclideanSpace ℝ (Fin d),
      let μ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun l ↦ lam (e l).1)
      let z : Z := WithLp.toLp 2 (y, μ)
      z ∈ Metric.closedBall zBar r_u →
      IsNLPKKTPoint r g₀ g θ.1 θ.2.1 θ.2.2 y lam →
      lam = liftFromFinset e μ ∧ GameTheory.IsVariationalInequalitySol K_Z (fun z' ↦ F z' θ) z := by
    intro θ hθ y lam μ z hz hk
    have hok := hball_ok z hz θ hθ
    have hlam_I3 : ∀ i ∈ I3, lam i = 0 := fun i hi3 ↦ by
      have hir : r ≤ i.val := by
        simp only [I3, nlpActiveI3, Finset.mem_filter, Finset.mem_univ, true_and] at hi3
        exact hi3.1
      exact (mul_eq_zero.mp (hk.2.2 i hir).2.2).resolve_right (sub_ne_zero.mpr (hok.2 i hi3).ne)
    have hlam_eq : lam = liftFromFinset e μ := by
      apply WithLp.ofLp_injective 2; ext i
      by_cases hi : i ∈ I12
      · rw [liftFromFinset_apply_mem e μ hi]; simp [μ]
      · rw [liftFromFinset_apply_notMem e μ hi]
        exact hlam_I3 i (by by_contra h; exact hi ((hpart i).mpr h))
    have hg_I1_eq : ∀ i ∈ I1, g i (θ.2.1, y) = θ.2.2 i := fun i hi1 ↦ by
      by_cases hir : i.val < r
      · exact hk.2.1 i hir
      · have hle : r ≤ i.val := le_of_not_gt hir
        let l : Fin k := e.symm ⟨i, Finset.mem_union_left I2 hi1⟩
        have hel : (e l).1 = i := by simp [l]
        have hpos : 0 < lam i := by simpa [z, μ, hel] using hok.1 l (hel ▸ hle) (hel ▸ hi1)
        exact sub_eq_zero.mp ((mul_eq_zero.mp (hk.2.2 i hle).2.2).resolve_left hpos.ne')
    refine ⟨hlam_eq, (isVariationalInequalitySol_prod_univ_iff').mpr ⟨?_, ?_⟩⟩
    · change θ.1 + nlpGradY g₀ θ.2.1 y + ∑ l : Fin k, μ l • nlpGradY (g (e l).1) θ.2.1 y +
          ρ₀ • ∑ l1 : Fin k1, (g (e1 l1).1 (θ.2.1, y) - θ.2.2 (e1 l1).1) •
            nlpGradY (g (e1 l1).1) θ.2.1 y = 0
      have hpen : ∑ l1 : Fin k1, (g (e1 l1).1 (θ.2.1, y) - θ.2.2 (e1 l1).1) •
          nlpGradY (g (e1 l1).1) θ.2.1 y = 0 :=
        Finset.sum_eq_zero fun l1 _ ↦ by rw [hg_I1_eq (e1 l1).1 (e1 l1).2, sub_self, zero_smul]
      have hsum_eq : ∑ l : Fin k, μ l • nlpGradY (g (e l).1) θ.2.1 y =
          ∑ i : Fin d, lam i • nlpGradY (g i) θ.2.1 y :=
        sum_equiv_univ_of_eq_zero e (fun i ↦ lam i • nlpGradY (g i) θ.2.1 y) fun i hi ↦ by
          rw [hlam_I3 i (by by_contra h; exact hi ((hpart i).mpr h)), zero_smul]
      rw [hpen, smul_zero, add_zero, hsum_eq]; exact hk.1
    · rw [isVariationalInequalitySol_cone_iff (fun l ↦ (e l).1 ∈ I2)]
      refine ⟨fun l hl2 ↦ ?_, fun l hnot2 ↦ ?_⟩
      · have hir : r ≤ (e l).1.val := by
          simp only [I2, nlpActiveI2, Finset.mem_filter, Finset.mem_univ, true_and] at hl2
          exact hl2.1
        obtain ⟨hgu, hlam0, hcs⟩ := hk.2.2 (e l).1 hir
        change 0 ≤ lam (e l).1 ∧ 0 ≤ -(g (e l).1 (θ.2.1, y) - θ.2.2 (e l).1) ∧
          lam (e l).1 * -(g (e l).1 (θ.2.1, y) - θ.2.2 (e l).1) = 0
        exact ⟨hlam0, by linarith, by linarith⟩
      · have hi1 : (e l).1 ∈ I1 := (Finset.mem_union.mp (e l).2).resolve_right hnot2
        change -(g (e l).1 (θ.2.1, y) - θ.2.2 (e l).1) = 0
        rw [hg_I1_eq (e l).1 hi1, sub_self, neg_zero]
  let r_z : ℝ := r_u / 2
  have hrz_pos : 0 < r_z := half_pos hru_pos
  let δ' : ℝ := min δ (r_z / (L_z + 1))
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (div_pos hrz_pos (by linarith))
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  let sol : (EuclideanSpace ℝ (Fin n) × W × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) := fun θ ↦
    ((WithLp.ofLp (zStar θ)).1, liftFromFinset e (WithLp.ofLp (zStar θ)).2)
  refine ⟨δ', hδ'_pos, r_z, hrz_pos, L_z, hLz_nn, sol, ?_, ?_, ?_, ?_⟩
  · change ((WithLp.ofLp (zStar (cBar, wBar, uBar))).1,
      liftFromFinset e (WithLp.ofLp (zStar (cBar, wBar, uBar))).2) = (yBar, lamBar)
    rw [hzStar_bar]; exact Prod.ext rfl hlift_bar
  · intro θ hθ
    have hθδ := Metric.closedBall_subset_closedBall hδ'_le hθ
    have hspec := hzStar_spec θ hθδ
    have hdist_z : ‖zStar θ - zBar‖ ≤ r_z := by
      have h1 : ‖zStar θ - zBar‖ ≤ L_z * dist θ (cBar, wBar, uBar) := by
        simpa [hzStar_bar] using
          hzStar_lip θ hθδ (cBar, wBar, uBar) (Metric.mem_closedBall_self hδ_pos.le)
      have h2 : dist θ (cBar, wBar, uBar) ≤ r_z / (L_z + 1) :=
        (Metric.mem_closedBall.mp hθ).trans (min_le_right _ _)
      calc ‖zStar θ - zBar‖ ≤ L_z * dist θ (cBar, wBar, uBar) := h1
        _ ≤ (L_z + 1) * (r_z / (L_z + 1)) :=
            (mul_le_mul_of_nonneg_left h2 hLz_nn).trans
              (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hrz_pos.le (by linarith)))
        _ = r_z := mul_div_cancel₀ r_z (by linarith)
    have hcomp1 : ‖(WithLp.ofLp (zStar θ)).1 - yBar‖ ≤ r_z :=
      (norm_ofLp_fst_le (zStar θ - zBar)).trans hdist_z
    have hcomp2 : ‖liftFromFinset e (WithLp.ofLp (zStar θ)).2 - lamBar‖ ≤ r_z := by
      rw [← hlift_bar, norm_sub_liftFromFinset]
      exact (norm_ofLp_snd_le (zStar θ - zBar)).trans hdist_z
    exact ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hcomp1),
      Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hcomp2),
      hvi_to_kkt θ (Metric.closedBall_subset_closedBall hδ_le hθδ) (zStar θ) hspec.1 hspec.2⟩
  · intro θ hθ y hy lam hlam hk
    have hθδ := Metric.closedBall_subset_closedBall hδ'_le hθ
    let μ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun l ↦ lam (e l).1)
    let z : Z := WithLp.toLp 2 (y, μ)
    have hz_mem : z ∈ Metric.closedBall zBar r_u := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖z - zBar‖ ^ 2 = ‖y - yBar‖ ^ 2 + ‖μ - μBar‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 (z - zBar)
      have hy_le : ‖y - yBar‖ ≤ r_z := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
      have hμ_le : ‖μ - μBar‖ ≤ r_z :=
        (norm_sub_restrict_le e lam lamBar).trans
          (by rwa [Metric.mem_closedBall, dist_eq_norm] at hlam)
      have h1 : ‖y - yBar‖ ^ 2 ≤ r_z ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy_le 2
      have h2 : ‖μ - μBar‖ ^ 2 ≤ r_z ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hμ_le 2
      dsimp [r_z] at h1 h2
      nlinarith [norm_nonneg (z - zBar), hru_pos, sq_nonneg r_u]
    obtain ⟨hlam_lift, hvi⟩ := hkkt_to_vi θ (Metric.closedBall_subset_closedBall hδ_le hθδ)
      y lam hz_mem hk
    have hz_eq : z = zStar θ := hzStar_uniq θ hθδ z hz_mem hvi
    exact Prod.ext (congrArg (fun u : Z ↦ (WithLp.ofLp u).1) hz_eq)
      (by rw [hlam_lift]; exact congrArg (fun u : Z ↦ liftFromFinset e (WithLp.ofLp u).2) hz_eq)
  · intro θ₁ hθ₁ θ₂ hθ₂
    have h1 := hzStar_lip θ₁ (Metric.closedBall_subset_closedBall hδ'_le hθ₁)
      θ₂ (Metric.closedBall_subset_closedBall hδ'_le hθ₂)
    have hd1 : dist (sol θ₁).1 (sol θ₂).1 ≤ ‖zStar θ₁ - zStar θ₂‖ := by
      rw [dist_eq_norm]; exact norm_ofLp_fst_le (zStar θ₁ - zStar θ₂)
    have hd2 : dist (sol θ₁).2 (sol θ₂).2 ≤ ‖zStar θ₁ - zStar θ₂‖ := by
      rw [dist_eq_norm]; dsimp only [sol]; rw [norm_sub_liftFromFinset]
      exact norm_ofLp_snd_le (zStar θ₁ - zStar θ₂)
    exact (max_le hd1 hd2).trans h1

/-- `C²` smoothness of `(w, y) ↦ ⟪f w, y⟫_ℝ` for any `C²` map `f`. -/
lemma contDiff_inner_fst {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
    {f : W → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun p : W × EuclideanSpace ℝ (Fin n) ↦ ⟪f p.1, p.2⟫_ℝ) := by
  have heq : (fun p : W × EuclideanSpace ℝ (Fin n) ↦ ⟪f p.1, p.2⟫_ℝ) =
      fun p ↦ ∑ j : Fin n, (f p.1) j * p.2 j := by funext p; simp [PiLp.inner_apply, mul_comm]
  rw [heq]
  exact ContDiff.sum fun j _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hf.comp contDiff_fst)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd))

/-- Partial `y`-gradient of `(w, y) ↦ ⟪f w, y⟫_ℝ` equals `f w`. -/
lemma nlpGradY_inner_fst {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
    {f : W → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    (w : W) (y : EuclideanSpace ℝ (Fin n)) :
    nlpGradY (fun p : W × EuclideanSpace ℝ (Fin n) ↦ ⟪f p.1, p.2⟫_ℝ) w y = f w := by
  apply ext_inner_right ℝ; intro v
  have hlin : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin n) ↦ ⟪f w, y'⟫_ℝ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (f w)) y := by
    have heq : (fun y' : EuclideanSpace ℝ (Fin n) ↦ ⟪f w, y'⟫_ℝ) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (f w) := by
      funext y'; simp [InnerProductSpace.toDual_apply_apply]
    rw [heq]; exact ContinuousLinearMap.hasFDerivAt _
  have h1 := (hasFDerivAt_partial_y
    (((contDiff_inner_fst hf).differentiable (by norm_num)) (w, y))).unique hlin
  simpa [InnerProductSpace.toDual_apply_apply] using congrArg (fun L ↦ L v) h1

/-- `C²` smoothness of row extraction `w ↦ w(i, ·)` on `EuclideanSpace ℝ (Fin m × Fin n)`. -/
lemma contDiff_rowProj {m n : ℕ} (i : Fin m) :
    ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin m × Fin n) ↦
      (WithLp.toLp 2 fun j : Fin n ↦ w (i, j) : EuclideanSpace ℝ (Fin n))) := by
  let L : EuclideanSpace ℝ (Fin m × Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun w ↦ WithLp.toLp 2 fun j ↦ w (i, j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact L.toContinuousLinearMap.contDiff

/-- Partial `y`-gradient of the identically zero function vanishes. -/
lemma nlpGradY_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
    (w : W) (y : EuclideanSpace ℝ (Fin n)) :
    nlpGradY (fun _ : W × EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) w y = 0 := by
  apply ext_inner_right ℝ; intro v; rw [inner_nlpGradY, inner_zero_left]; simp

/-- Any vector in `ℝ^n` orthogonal to `n` linearly independent vectors vanishes. -/
lemma ortho_eq_zero_of_card_eq_linearIndependent {n d : ℕ} {S : Finset (Fin d)}
    {g : Fin d → EuclideanSpace ℝ (Fin n)} (hcard : S.card = n)
    (hli : LinearIndependent ℝ (fun i : ↥S ↦ g i.1)) {v : EuclideanSpace ℝ (Fin n)}
    (horth : ∀ i ∈ S, ⟪g i, v⟫_ℝ = 0) : v = 0 := by
  have htop : Submodule.span ℝ (Set.range fun i : ↥S ↦ g i.1) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_eq_card hli, Fintype.card_coe, hcard, finrank_euclideanSpace_fin]
  have hv_mem : v ∈ Submodule.span ℝ (Set.range fun i : ↥S ↦ g i.1) := htop ▸ Submodule.mem_top
  refine inner_self_eq_zero.mp <| Submodule.span_induction (p := fun u _ ↦ ⟪u, v⟫_ℝ = 0)
    (by rintro _ ⟨i, rfl⟩; exact horth i.1 i.2) (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun r x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hv_mem

end ParametricNLP

/-! ### 2. Finite Proper Subspace Avoidance and Matrix Rank Perturbation -/

section SubspaceAvoidance

/-- A finite union of proper affine subspaces in a finite-dimensional real normed space cannot
contain any nonempty open ball; equivalently, every point has arbitrarily close points outside the
union. -/
theorem exists_dist_lt_notMem_affineSubspaces {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} (S : Finset ι) (H : ι → AffineSubspace ℝ E)
    (hproper : ∀ i ∈ S, H i ≠ ⊤) (x₀ : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, dist x x₀ < ε ∧ ∀ i ∈ S, x ∉ H i := by
  classical
  suffices ∀ (T : Finset ι), (∀ i ∈ T, H i ≠ ⊤) → ∀ (c : E) (r : ℝ), 0 < r →
      ∃ c' : E, ∃ r' > 0, Metric.ball c' r' ⊆ Metric.ball c r ∧
        ∀ i ∈ T, Disjoint (Metric.ball c' r') (H i : Set E) by
    obtain ⟨c', r', hr', hsub, hdisj⟩ := this S hproper x₀ ε hε
    exact ⟨c', hsub (Metric.mem_ball_self hr'), fun i hi hc' ↦
      Set.disjoint_left.mp (hdisj i hi) (Metric.mem_ball_self hr') hc'⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ c r hr
    exact ⟨c, r, hr, Subset.rfl, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  | @insert a T' ha ih =>
    intro hT c r hr
    obtain ⟨c₁, r₁, hr₁, hsub₁, hdisj₁⟩ :=
      ih (fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)) c r hr
    have hnot_sub : ¬ Metric.ball c₁ r₁ ⊆ (H a : Set E) := by
      intro hsub
      apply hT a (Finset.mem_insert_self a T')
      rw [eq_top_iff]
      intro v _
      have hc₁ : c₁ ∈ H a := hsub (Metric.mem_ball_self hr₁)
      by_cases hv : v = c₁
      · exact hv ▸ hc₁
      · have hnorm : 0 < ‖v - c₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
        let t : ℝ := r₁ / (2 * ‖v - c₁‖)
        have ht_pos : 0 < t := by positivity
        let w : E := c₁ + t • (v - c₁)
        have hw_ball : w ∈ Metric.ball c₁ r₁ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub_w : w - c₁ = t • (v - c₁) := by simp [w]
          rw [hsub_w, norm_smul, Real.norm_of_nonneg ht_pos.le]
          dsimp [t]
          have : r₁ / (2 * ‖v - c₁‖) * ‖v - c₁‖ = r₁ / 2 := by field_simp [hnorm.ne']
          linarith
        have hw_mem : w ∈ H a := hsub hw_ball
        have hdir : t • (v - c₁) ∈ (H a).direction := by
          simpa [w, vsub_eq_sub] using AffineSubspace.vsub_mem_direction hw_mem hc₁
        have hdir' : v - c₁ ∈ (H a).direction := by
          simpa [smul_smul, inv_mul_cancel₀ ht_pos.ne'] using
            (H a).direction.smul_mem t⁻¹ hdir
        have hadd := AffineSubspace.vadd_mem_of_mem_direction hdir' hc₁
        simpa [vadd_eq_add] using hadd
    obtain ⟨p, hp_ball, hp_not⟩ := Set.not_subset.mp hnot_sub
    have hclosed : IsClosed (H a : Set E) := AffineSubspace.isClosed_of_finiteDimensional (H a)
    have hopen : IsOpen (Metric.ball c₁ r₁ ∩ (H a : Set E)ᶜ) :=
      Metric.isOpen_ball.inter hclosed.isOpen_compl
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hopen p ⟨hp_ball, hp_not⟩
    refine ⟨p, r₂, hr₂, (hball₂.trans Set.inter_subset_left).trans hsub₁, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact Set.disjoint_left.mpr fun x hx ↦ (hball₂ hx).2
    · exact (hdisj₁ i hi').mono_left (hball₂.trans Set.inter_subset_left)

/-- Finite union of proper linear subspaces avoidance in a finite-dimensional real normed space. -/
theorem exists_dist_lt_notMem_submodules {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} (S : Finset ι) (V : ι → Submodule ℝ E)
    (hproper : ∀ i ∈ S, V i ≠ ⊤) (x₀ : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, dist x x₀ < ε ∧ ∀ i ∈ S, x ∉ V i := by
  obtain ⟨x, hx, hnot⟩ := exists_dist_lt_notMem_affineSubspaces S (fun i ↦ (V i).toAffineSubspace)
    (fun i hi htop ↦ hproper i hi (by
      rw [eq_top_iff]; intro v _
      have hv : v ∈ (V i).toAffineSubspace := htop.symm ▸ trivial
      exact hv)) x₀ hε
  exact ⟨x, hx, fun i hi hv ↦ hnot i hi hv⟩

/-- Any square matrix `M` over `ℝ` has arbitrarily small diagonal perturbations `M + t I` that are
nonsingular. -/
theorem exists_small_diag_add_isUnit_det {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ IsUnit (M + t • (1 : Matrix (Fin m) (Fin m) ℝ)).det := by
  have hinf : (Set.Ioo (0 : ℝ) ε).Infinite := Set.Ioo_infinite hε
  have hfin : {t : ℝ | (-M).charpoly.eval t = 0}.Finite := by
    have hne : (-M).charpoly ≠ 0 := (-M).charpoly_monic.ne_zero
    exact ((-M).charpoly.roots.toFinset.finite_toSet).subset fun t ht ↦ by
      simpa [Polynomial.mem_roots hne] using ht
  obtain ⟨t, htIoo, ht_ne⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨t, htIoo.1, htIoo.2, isUnit_iff_ne_zero.mpr ?_⟩
  have hev : (-M).charpoly.eval t = (M + t • (1 : Matrix (Fin m) (Fin m) ℝ)).det := by
    rw [Matrix.eval_charpoly]
    congr 1; ext i j
    by_cases h : i = j <;> simp [h, Matrix.scalar_apply, add_comm]
  rw [← hev]
  exact ht_ne

/-- If `m ≤ n`, any `m × n` real matrix `A` can be perturbed by less than `ε` in Frobenius norm
to have linearly independent rows (full row rank `m`). -/
theorem exists_close_fullRowRank {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A' : Matrix (Fin m) (Fin n) ℝ,
      ‖(WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A' p.1 p.2) :
        EuclideanSpace ℝ (Fin m × Fin n)) -
       WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A p.1 p.2)‖ < ε ∧
      LinearIndependent ℝ (fun i : Fin m ↦ A' i) := by
  let emb : Fin m ↪ Fin n := Fin.castLEEmb hmn
  let M : Matrix (Fin m) (Fin m) ℝ := A.submatrix id emb
  have hm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) + 1 := by positivity
  obtain ⟨t, ht_pos, ht_lt, hdet⟩ :=
    exists_small_diag_add_isUnit_det M (div_pos hε hm_pos)
  let A' : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦
    A i j + if j = emb i then t else 0
  refine ⟨A', ?_, ?_⟩
  · have hnorm_sq : ‖(WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A' p.1 p.2) :
        EuclideanSpace ℝ (Fin m × Fin n)) -
       WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A p.1 p.2)‖ ^ 2 = (m : ℝ) * t ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, A',
        Matrix.of_apply, add_sub_cancel_left]
      rw [Fintype.sum_prod_type]
      simp
    have hle : ‖(WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A' p.1 p.2) :
        EuclideanSpace ℝ (Fin m × Fin n)) -
       WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A p.1 p.2)‖ ≤ Real.sqrt (m : ℝ) * t := by
      have hsq : (Real.sqrt (m : ℝ) * t) ^ 2 = (m : ℝ) * t ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      have hnn : 0 ≤ Real.sqrt (m : ℝ) * t := mul_nonneg (Real.sqrt_nonneg _) ht_pos.le
      nlinarith [norm_nonneg ((WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A' p.1 p.2) :
          EuclideanSpace ℝ (Fin m × Fin n)) - WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A p.1 p.2))]
    have hlt1 : Real.sqrt (m : ℝ) * t < (Real.sqrt (m : ℝ) + 1) * t := by nlinarith
    have hlt2 : (Real.sqrt (m : ℝ) + 1) * t < ε := by
      have := mul_lt_mul_of_pos_left ht_lt hm_pos
      rwa [mul_div_cancel₀ ε hm_pos.ne'] at this
    exact hle.trans_lt (hlt1.trans hlt2)
  · have hsub : A'.submatrix id emb = M + t • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i k
      by_cases hik : i = k
      · subst hik; simp [A', M]
      · have hne : emb k ≠ emb i := fun h ↦ hik (emb.injective h).symm
        simp [A', M, hik, hne]
    have hdet' : IsUnit (A'.submatrix id emb).det := hsub ▸ hdet
    have hdetT : IsUnit (A'.submatrix id emb)ᵀ.det := by rwa [Matrix.det_transpose]
    have hinj : Function.Injective (A'.submatrix id emb)ᵀ.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdetT)
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hker : (A'.submatrix id emb)ᵀ *ᵥ v = 0 := by
      ext k
      have hk := congrFun hv (emb k)
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hk
    have hv0 : v = 0 := hinj (by rw [hker, Matrix.mulVec_zero])
    exact fun i ↦ congrFun hv0 i

end SubspaceAvoidance

end Papers.arxiv_2510_03638
