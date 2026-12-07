module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zilong Cui and Ran Gu, "Heuristic Bundle Upper Bound Based Polyhedral Bundle Method for
Semidefinite Programming", arXiv:2510.12374 (v1), https://arxiv.org/abs/2510.12374.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ProximalBundle.Convergence
public import Papers.arxiv_2510_12374.Algorithm

/-!
# Global Convergence and $O(1/\varepsilon^3)$ Complexity of the Polyhedral Bundle Method

This module formalizes Section 4 (Theorem 4.1 at `jcm_template.tex:579–586` applied to
Algorithm 3.3 at `jcm_template.tex:482–514`) under fixed step size $t > 0$, unregularized
quadratic subproblem ($\xi = 0$), and known primal optimal rank $r^\star > 0$, linking
`Papers.arxiv_2510_12374.PolyhedralBundleTrace` to the proximal bundle framework
`PaperLib.Optimization.IsProximalBundleSeq` and instantiating Lemma 4.2 (`lipschitz_dualPenalty`)
and Theorem 2.1 (`dualPenalty_min_eq_dualOpt`).

## Main declarations

- `Papers.arxiv_2510_12374.PolyhedralBundleTrace`: bundled fixed-stepsize, unregularized trace of
  Algorithm 3.3 (`jcm_template.tex:482–514`) with `ξ = 0`.
- `Papers.arxiv_2510_12374.PolyhedralBundleTrace.st_consistent`: inductive preservation of
  `BundleState.IsConsistent` across iterations.
- `Papers.arxiv_2510_12374.PolyhedralBundleTrace.model`: sequence of lower approximation models
  `F_k(y) = lowerApproxModel ...`.
- `Papers.arxiv_2510_12374.polyhedralBundle_isProximalBundleSeq`: verifies that every
  `PolyhedralBundleTrace` satisfies `PaperLib.Optimization.IsProximalBundleSeq` via Lemma 4.1
  (`jcm_template.tex:518–576`) and `proximal_lowerApprox_eq_of_qp_min`.
- `Papers.arxiv_2510_12374.polyhedralBundle_global_complexity`: explicit
  $O(12 M^2 D^4 / (\beta(1-\beta) t \varepsilon^3))$ iteration complexity bound with
  $M = \|b\|_2 + \rho \|\mathcal{A}^T\|_{\mathrm{op}}$ in the small-$\varepsilon$ regime
  `t * ε ≤ D ^ 2` (Section 4, Theorem 4.1 application).
- `Papers.arxiv_2510_12374.polyhedralBundle_global_complexity_unconditional`: unconditional
  non-asymptotic iteration complexity bound valid for every $\varepsilon > 0$ without
  `t * ε ≤ D ^ 2`.
- `Papers.arxiv_2510_12374.polyhedralBundle_asymptotic_complexity`: $O(1/\varepsilon^3)$
  asymptotic complexity bound for $\varepsilon \in (0, 1]$ without `t * ε ≤ D ^ 2`.
- `Papers.arxiv_2510_12374.finTwo_polyhedralBundle_convergence_witness`: concrete nontrivial
  `Fin 2` dynamic bundle trace witness validating Lemma 4.1, `IsProximalBundleSeq`, and Section 4
  global convergence jointly.

## Source correspondence

Formalizes Section 4 (`jcm_template.tex:516–609`, and the Section 4 convergence application of
Theorem 4.1 at `jcm_template.tex:579–586,606–609`) of `arXiv:2510.12374v1`:
- Section 3.4 / 4 (`jcm_template.tex:482–514`): `PolyhedralBundleTrace`,
  `PolyhedralBundleTrace.st_consistent`, `polyhedralBundle_isProximalBundleSeq`.
- Section 4 (Theorem 4.1 application, `jcm_template.tex:579–586,606–609`):
  `polyhedralBundle_global_complexity`, `polyhedralBundle_global_complexity_unconditional`,
  `polyhedralBundle_asymptotic_complexity`.

## Formalization Notes

1. Section 4 (`jcm_template.tex:517,551,606–609`) states the $O(1/\varepsilon^3)$ complexity
   assuming fixed step size $t > 0$, known optimal rank $r^\star > 0$, and Lemma 4.1
   (`jcm_template.tex:518–576`), which itself holds for the unregularized subproblem (2.13)
   ($\xi = 0$, `jcm_template.tex:290`) whereas Algorithm 3.3 (`jcm_template.tex:490`) uses
   regularized (2.14) ($\xi > 0$, `jcm_template.tex:300`). Our formalization captures the exact
   unregularized fixed-stepsize theorem (`ξ = 0`, fixed `t > 0`).
2. Theorem 4.1 (`jcm_template.tex:579–586`) writes the leading-order bound in $\mathcal{O}(\cdot)$
   notation; `polyhedralBundle_global_complexity` makes the leading-term bound
   `26 * (12 * M ^ 2 * D ^ 4 / (β * (1 - β) * t * ε ^ 3))` explicit under the small-$\varepsilon$
   regime `t * ε ≤ D ^ 2`, while `polyhedralBundle_global_complexity_unconditional` (for all
   $\varepsilon > 0$) and `polyhedralBundle_asymptotic_complexity` (for $\varepsilon \in (0, 1]$)
   omit `t * ε ≤ D ^ 2`.
-/

public section

open scoped Matrix InnerProductSpace RealInnerProductSpace
open PaperLib

namespace Papers.arxiv_2510_12374

/-! ### 1. Global convergence and O(1/ε³) complexity of Algorithm 3.3 (Section 4) -/

section Convergence

variable {m n : ℕ}

/-- Bundled trace of an unregularized fixed-stepsize (`ξ = 0`, fixed `t > 0`) run of Algorithm 3.3
(`jcm_template.tex:482–514`) for known rank `rStar > 0`, recording at every step `k` the iterate
`y k`, candidate `z (k + 1)`, bundle dimension `len k`, consistent bundle state `st k`, QP
minimizer `u k` of (2.13), aggregated index set `pBar k`, and newly added unit eigenvectors `V k`
from `C - A.adjoint z (k + 1)`. -/
structure PolyhedralBundleTrace (m n rStar : ℕ) [NeZero n]
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (ρ t β : ℝ) where
  /-- Current stability center sequence `y_k`. -/
  y : ℕ → EuclideanSpace ℝ (Fin m)
  /-- Candidate iterate sequence `z_k`. -/
  z : ℕ → EuclideanSpace ℝ (Fin m)
  /-- Number of active bundles `l_k`. -/
  len : ℕ → ℕ
  /-- Bundle state `(W_k, P_k, …)` at iteration `k`. -/
  st : ∀ k : ℕ, BundleState m n (len k)
  /-- QP minimizer `u_k ∈ simplexBall (len k + 1) ρ` at iteration `k`. -/
  u : ∀ k : ℕ, EuclideanSpace ℝ (Fin (len k + 1))
  /-- Aggregated bundle indices `\bar{p}_k` at iteration `k`. -/
  pBar : ∀ k : ℕ, Finset (Fin (len k))
  /-- Newly computed eigenvectors `V_{k+1}` of `C - Aᵀ z_{k+1}`. -/
  V : ℕ → Fin rStar → EuclideanSpace ℝ (Fin n)
  /-- Consistency invariant of initial state `st 0`. -/
  st0_consistent : (st 0).IsConsistent A C
  /-- At each step `k`, `u k` lies in `simplexBall` and minimizes unregularized (2.13). -/
  u_mem : ∀ k : ℕ, u k ∈ simplexBall (len k + 1) ρ
  u_min : ∀ k : ℕ, ∀ u' ∈ simplexBall (len k + 1) ρ,
    polyhedralQPObj A b C (st k).W (st k).P t 0 (y k) (u k) ≤
      polyhedralQPObj A b C (st k).W (st k).P t 0 (y k) u'
  /-- Candidate update `z_{k+1} = y_k + t (b - B_k u_k)`. -/
  z_succ_eq : ∀ k : ℕ,
    z (k + 1) = y k + t • (b - polyhedralDataOp A (st k).W (st k).P (u k))
  /-- Eigenvector columns `V k` have norm ≤ 1 and include a unit eigenvector of
  `Aᵀ z_{k+1} - C` achieving `maxEig`. -/
  V_norm : ∀ k j, ‖V k j‖ ≤ 1
  V_maxEig : ∀ k : ℕ, ∃ j₀ : Fin rStar, ‖V k j₀‖ = 1 ∧
    (A.adjoint (z (k + 1)) - C).toMatrix *ᵥ (V k j₀).ofLp =
      maxEig (A.adjoint (z (k + 1)) - C) • (V k j₀).ofLp
  /-- Bundle state recursion (3.1)–(3.5) (up to `len (k + 1)` equality). -/
  len_succ : ∀ k : ℕ, len (k + 1) = nextBundleLen (pBar k) rStar
  st_succ : ∀ k : ℕ, st (k + 1) = len_succ k ▸
    (st k).update A C ((u k).ofLp 0) (fun j ↦ (u k).ofLp j.succ) (pBar k) (V k)
  /-- Serious / null step center update ((2.3), Algorithm 3.3 lines 11–18). -/
  step_rule : ∀ k : ℕ,
    let model_k := lowerApproxModel A b C (st k).W (st k).P ρ
    (β * (dualPenalty A b C ρ (y k) - model_k (z (k + 1))) ≤
        dualPenalty A b C ρ (y k) - dualPenalty A b C ρ (z (k + 1)) → y (k + 1) = z (k + 1)) ∧
    (¬ (β * (dualPenalty A b C ρ (y k) - model_k (z (k + 1))) ≤
        dualPenalty A b C ρ (y k) - dualPenalty A b C ρ (z (k + 1))) → y (k + 1) = y k)

private lemma bundleState_isConsistent_cast {l l' : ℕ} (h : l' = l)
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)} {st : BundleState m n l}
    (hst : st.IsConsistent A C) :
    (h ▸ st).IsConsistent A C := by
  subst h
  exact hst

/-- Every bundle state along a `PolyhedralBundleTrace` remains consistent. -/
theorem PolyhedralBundleTrace.st_consistent [NeZero n] {rStar : ℕ}
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)}
    {ρ t β : ℝ} (tr : PolyhedralBundleTrace m n rStar A b C ρ t β) (k : ℕ) :
    (tr.st k).IsConsistent A C := by
  induction k with
  | zero => exact tr.st0_consistent
  | succ k ih =>
    have hnext : ((tr.st k).update A C ((tr.u k).ofLp 0)
        (fun j ↦ (tr.u k).ofLp j.succ) (tr.pBar k) (tr.V k)).IsConsistent A C :=
      BundleState.isConsistent_update ih ((tr.u_mem k).1 0)
        (fun j ↦ (tr.u_mem k).1 j.succ) (tr.pBar k) (tr.V_norm k)
    rw [tr.st_succ k]
    exact bundleState_isConsistent_cast (tr.len_succ k) hnext

/-- Sequence of lower approximation models `F_k` extracted from a `PolyhedralBundleTrace`. -/
noncomputable def PolyhedralBundleTrace.model [NeZero n] {rStar : ℕ}
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)}
    {ρ t β : ℝ} (tr : PolyhedralBundleTrace m n rStar A b C ρ t β)
    (k : ℕ) : EuclideanSpace ℝ (Fin m) → ℝ :=
  lowerApproxModel A b C (tr.st k).W (tr.st k).P ρ

private lemma lowerApproxModel_cast {l l' : ℕ} (h : l' = l)
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (st : BundleState m n l) (ρ : ℝ) :
    lowerApproxModel A b C (h ▸ st).W (h ▸ st).P ρ =
      lowerApproxModel A b C st.W st.P ρ := by
  subst h
  rfl

/-- **Main Bridge (Section 4)**: Every fixed-stepsize, unregularized polyhedral bundle trace
satisfies `Optimization.IsProximalBundleSeq` for `dualPenalty A b C ρ`. -/
theorem polyhedralBundle_isProximalBundleSeq [NeZero n] {rStar : ℕ}
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)}
    {ρ t β : ℝ} (hρ : 0 ≤ ρ) (ht : 0 < t)
    (tr : PolyhedralBundleTrace m n rStar A b C ρ t β) :
    Optimization.IsProximalBundleSeq (dualPenalty A b C ρ) t β tr.y tr.z tr.model := by
  have hstep : ∀ k : ℕ,
      (∀ w, tr.model (k + 1) w ≤ dualPenalty A b C ρ w) ∧
      (∃ g, (∀ w, dualPenalty A b C ρ (tr.z (k + 1)) + ⟪g, w - tr.z (k + 1)⟫_ℝ ≤
          dualPenalty A b C ρ w) ∧
        (∀ w, dualPenalty A b C ρ (tr.z (k + 1)) + ⟪g, w - tr.z (k + 1)⟫_ℝ ≤
          tr.model (k + 1) w)) ∧
      (∀ w, tr.model k (tr.z (k + 1)) +
          ⟪(1 / t) • (tr.y k - tr.z (k + 1)), w - tr.z (k + 1)⟫_ℝ ≤
        tr.model (k + 1) w) := by
    intro k
    have hlem2 := lowerApproxModel_step_eq_cond1_to_cond3 (tr.st_consistent k) hρ ht
      (tr.u_mem k) (tr.u_min k) (tr.pBar k) (tr.V_norm k)
      (by simpa [tr.z_succ_eq k] using tr.V_maxEig k)
    let stNext := (tr.st k).update A C ((tr.u k).ofLp 0) (fun j ↦ (tr.u k).ofLp j.succ)
      (tr.pBar k) (tr.V k)
    have hmod_eq : tr.model (k + 1) =
        lowerApproxModel A b C stNext.W stNext.P ρ := by
      dsimp only [PolyhedralBundleTrace.model]
      rw [tr.st_succ k]
      exact lowerApproxModel_cast (tr.len_succ k) A b C stNext ρ
    refine ⟨fun w ↦ ?_, ?_, fun w ↦ ?_⟩
    · rw [hmod_eq]
      exact hlem2.1 w
    · obtain ⟨g, hg1, hg2⟩ := hlem2.2.1
      refine ⟨g, fun w ↦ ?_, fun w ↦ ?_⟩
      · simpa only [← tr.z_succ_eq k] using hg1 w
      · rw [hmod_eq]
        simpa only [← tr.z_succ_eq k] using hg2 w
    · rw [hmod_eq]
      exact (tr.z_succ_eq k).symm ▸ hlem2.2.2 w
  rw [Optimization.isProximalBundleSeq_def]
  refine ⟨fun k ↦ convexOn_lowerApproxModel A b C (tr.st k).W (tr.st k).P hρ,
    fun k w ↦ ?_, tr.step_rule, fun k w ↦ ?_,
    fun k ↦ (hstep k).2.1, fun k w ↦ (hstep k).2.2 w⟩
  · have hqp := (proximal_lowerApprox_eq_of_qp_min hρ ht (tr.u_mem k) (tr.u_min k)).1 w
    simpa [PolyhedralBundleTrace.model, tr.z_succ_eq k] using hqp
  · exact lowerApproxModel_le_dualPenalty hρ (tr.st_consistent k).1
      (tr.st_consistent k).2.1 (tr.st_consistent k).2.2.1 w

/-- **Section 4 Global Convergence & $O(1/\varepsilon^3)$ Complexity (Theorem 4.1 application)**:
Under fixed stepsize `t > 0`, unregularized QP (`ξ = 0`), descent factor `0 < β < 1`, Slater's
conditions (`hP`, `hD`), and penalty threshold `ρ > sup_{X^* ∈ P^*} Tr(X^*)`, if the dual
optimal solution set is reached within bounded distance `D` (`infDist (y_k) C ≤ D`), then
Algorithm 3.3 achieves `F(y_k) - F^* ≤ ε` within `O(12 M^2 D^4 / (β (1 - β) t ε^3))` steps,
where `M = ‖b‖ + ρ * ‖A.adjoint‖` (Lemma 4.2). -/
theorem polyhedralBundle_global_complexity [NeZero n] {rStar : ℕ}
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)}
    {ρ t β D ε : ℝ} (hρ_nn : 0 ≤ ρ) (ht : 0 < t) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hD : 0 ≤ D) (hε : 0 < ε) (hregime : t * ε ≤ D ^ 2)
    (hP : HasPrimalSlater A b) (hD_slater : HasDualSlater A C)
    (hρ : ∀ XStar, IsPrimalOptimal A b C XStar → XStar.toMatrix.trace < ρ)
    (tr : PolyhedralBundleTrace m n rStar A b C ρ t β)
    {yStar : EuclideanSpace ℝ (Fin m)} {SStar : Matrix.SymmFrobenius (Fin n)}
    (hyOpt : IsDualOptimal A b C yStar SStar)
    (hdist : ∀ k : ℕ,
      Metric.infDist (tr.y k) {y | dualPenalty A b C ρ y = dualPenalty A b C ρ yStar} ≤ D) :
    let M : ℝ := ‖b‖ + ρ * ‖A.adjoint‖
    ∃ k : ℕ,
      (k : ℝ) ≤ 26 * (12 * M ^ 2 * D ^ 4 / (β * (1 - β) * t * ε ^ 3)) ∧
      dualPenalty A b C ρ (tr.y k) - dualPenalty A b C ρ yStar ≤ ε := by
  have hmin := dualPenalty_min_eq_dualOpt hP hD_slater hρ hyOpt
  have hseq := polyhedralBundle_isProximalBundleSeq hρ_nn ht tr
  have hM : 0 ≤ ‖b‖ + ρ * ‖A.adjoint‖ := by positivity
  exact hseq.exists_suboptimality_le_of_mul_le_sq
    (convexOn_dualPenalty A b C hρ_nn) hM hD ht hβ0 hβ1 hε hregime
    (lipschitz_dualPenalty A b C hρ_nn) hmin.1
    ⟨yStar, rfl⟩ hdist

/-- **Unconditional non-asymptotic convergence of Algorithm 3.3 (Section 4)**: under the same
hypotheses as `polyhedralBundle_global_complexity`, without requiring the small-$\varepsilon$
regime `t * ε ≤ D ^ 2`, every `ε > 0` is reached within an explicit polynomial bound in `1 / ε`. -/
theorem polyhedralBundle_global_complexity_unconditional [NeZero n] {rStar : ℕ}
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)}
    {ρ t β D ε : ℝ} (hρ_nn : 0 ≤ ρ) (ht : 0 < t) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hD : 0 ≤ D) (hε : 0 < ε)
    (hP : HasPrimalSlater A b) (hD_slater : HasDualSlater A C)
    (hρ : ∀ XStar, IsPrimalOptimal A b C XStar → XStar.toMatrix.trace < ρ)
    (tr : PolyhedralBundleTrace m n rStar A b C ρ t β)
    {yStar : EuclideanSpace ℝ (Fin m)} {SStar : Matrix.SymmFrobenius (Fin n)}
    (hyOpt : IsDualOptimal A b C yStar SStar)
    (hdist : ∀ k : ℕ,
      Metric.infDist (tr.y k) {y | dualPenalty A b C ρ y = dualPenalty A b C ρ yStar} ≤ D) :
    let M : ℝ := ‖b‖ + ρ * ‖A.adjoint‖
    ∃ k : ℕ,
      (k : ℝ) ≤
        256 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t * ε ^ 3) +
        32 * M ^ 2 * D ^ 2 / ((1 - β) * ε ^ 2) +
        160 * t * M ^ 2 / (β * (1 - β) * ε) +
        12 * D ^ 2 / (β * t * ε) +
        12 * M * D / (β * ε) + 5 ∧
      dualPenalty A b C ρ (tr.y k) - dualPenalty A b C ρ yStar ≤ ε := by
  have hmin := dualPenalty_min_eq_dualOpt hP hD_slater hρ hyOpt
  have hseq := polyhedralBundle_isProximalBundleSeq hρ_nn ht tr
  have hM : 0 ≤ ‖b‖ + ρ * ‖A.adjoint‖ := by positivity
  exact hseq.exists_suboptimality_le
    (convexOn_dualPenalty A b C hρ_nn) hM hD ht hβ0 hβ1 hε
    (lipschitz_dualPenalty A b C hρ_nn) hmin.1
    ⟨yStar, rfl⟩ hdist

/-- **Asymptotic $O(1/\varepsilon^3)$ version of Algorithm 3.3 convergence**: under the same
hypotheses, there exists `C_alg > 0` depending only on `(‖b‖ + ρ ‖Aᵀ‖, D, β, t)` such that for
every `ε ∈ (0, 1]`, some iterate reaches `F(y_k) - F^* ≤ ε` within `C_alg / ε^3` iterations. -/
theorem polyhedralBundle_asymptotic_complexity [NeZero n] {rStar : ℕ}
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)}
    {ρ t β D : ℝ} (hρ_nn : 0 ≤ ρ) (ht : 0 < t) (hβ0 : 0 < β) (hβ1 : β < 1) (hD : 0 ≤ D)
    (hP : HasPrimalSlater A b) (hD_slater : HasDualSlater A C)
    (hρ : ∀ XStar, IsPrimalOptimal A b C XStar → XStar.toMatrix.trace < ρ)
    (tr : PolyhedralBundleTrace m n rStar A b C ρ t β)
    {yStar : EuclideanSpace ℝ (Fin m)} {SStar : Matrix.SymmFrobenius (Fin n)}
    (hyOpt : IsDualOptimal A b C yStar SStar)
    (hdist : ∀ k : ℕ,
      Metric.infDist (tr.y k) {y | dualPenalty A b C ρ y = dualPenalty A b C ρ yStar} ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ k : ℕ, (k : ℝ) ≤ K / ε ^ 3 ∧
        dualPenalty A b C ρ (tr.y k) - dualPenalty A b C ρ yStar ≤ ε := by
  have hmin := dualPenalty_min_eq_dualOpt hP hD_slater hρ hyOpt
  have hseq := polyhedralBundle_isProximalBundleSeq hρ_nn ht tr
  have hM : 0 ≤ ‖b‖ + ρ * ‖A.adjoint‖ := by positivity
  exact hseq.exists_suboptimality_le_eventually
    (convexOn_dualPenalty A b C hρ_nn) hM hD ht hβ0 hβ1
    (lipschitz_dualPenalty A b C hρ_nn) hmin.1
    ⟨yStar, rfl⟩ hdist

end Convergence

/-! ### 2. Concrete nontrivial Fin 2 intended-domain witness -/

section Witness

/-- Concrete nontrivial `Fin 2` witness jointly inhabiting `HasPrimalSlater`, `HasDualSlater`,
`hρ`, `IsDualOptimal`, and a dynamic `PolyhedralBundleTrace` starting at `y₀ = 1` and reaching
optimal `y₁ = 0` in one step, validating Lemma 4.1, `IsProximalBundleSeq`, and Section 4 global
complexity jointly on a nontrivial `Fin 2` SDP. -/
theorem finTwo_polyhedralBundle_convergence_witness :
    let A0 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) := sdpConstraintOp ![A0]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    ∃ tr : PolyhedralBundleTrace 1 2 1 A b C 2 1 (1 / 2),
      tr.y 0 = WithLp.toLp 2 ![1] ∧
      tr.y 1 = yStar ∧
      Optimization.IsProximalBundleSeq (dualPenalty A b C 2) 1 (1 / 2) tr.y tr.z tr.model ∧
      (∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ k : ℕ, (k : ℝ) ≤ K / ε ^ 3 ∧
          dualPenalty A b C 2 (tr.y k) - dualPenalty A b C 2 yStar ≤ ε) := by
  let A0 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) := sdpConstraintOp ![A0]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hA_e00 : A (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0) = WithLp.toLp 2 ![1] := by
    ext i; fin_cases i
    change (sdpConstraintOp ![A0] _).ofLp 0 = 1
    rw [sdpConstraintOp_apply, Matrix.cons_val_fin_one,
      Matrix.SymmFrobenius.inner_symmSingle_self_left]
    simp
  have houter_e0 : Matrix.SymmFrobenius.outerSelf e0 =
      Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [e0, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hCe0 : ⟪C, Matrix.SymmFrobenius.outerSelf e0⟫_ℝ = 0 := by
    rw [houter_e0, Matrix.SymmFrobenius.inner_symmSingle_self_right]
    simp [C, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  let lenK : ℕ → ℕ := fun k ↦ if k = 0 then 0 else 1
  let st0 : BundleState 1 2 0 :=
    { W := Matrix.SymmFrobenius.symmSingle 0 0
      P := Fin.elim0
      aBar := 0
      BBar := WithLp.toLp 2 ![1]
      aHat := Fin.elim0
      BHat := Fin.elim0 }
  let st1 : BundleState 1 2 1 :=
    { W := Matrix.SymmFrobenius.symmSingle 0 0
      P := fun _ ↦ e0
      aBar := 0
      BBar := WithLp.toLp 2 ![1]
      aHat := fun _ ↦ 0
      BHat := fun _ ↦ WithLp.toLp 2 ![1] }
  have hst0 : st0.IsConsistent A C := by
    refine ⟨Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 0, ?_,
      fun j ↦ j.elim0, ?_, hA_e00.symm, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
    · simp [st0, Matrix.trace, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    · simp [st0, C, Matrix.SymmFrobenius.inner_symmSingle_self_right,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  let yK : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ if k = 0 then WithLp.toLp 2 ![1] else yStar
  let zK : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ yStar
  let stK : ∀ k : ℕ, BundleState 1 2 (lenK k) := fun k ↦ match k with
    | 0 => st0
    | _ + 1 => st1
  let uK : ∀ k : ℕ, EuclideanSpace ℝ (Fin (lenK k + 1)) := fun k ↦ match k with
    | 0 => WithLp.toLp 2 ![2]
    | _ + 1 => WithLp.toLp 2 ![1, 0]
  let pBarK : ∀ k : ℕ, Finset (Fin (lenK k)) := fun k ↦ match k with
    | 0 => ∅
    | _ + 1 => Finset.univ
  let VK : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ e0
  have hlen_succ : ∀ k : ℕ, lenK (k + 1) = nextBundleLen (pBarK k) 1 := fun k ↦ by
    cases k with
    | zero => rw [nextBundleLen_def]; simp [lenK, pBarK]
    | succ k =>
      dsimp only [lenK, pBarK]
      rw [nextBundleLen_def]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, and_self, ↓reduceIte, ↓dreduceIte,
        Nat.right_eq_add, Finset.card_eq_zero]
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_univ x)
  have hst_succ : ∀ k : ℕ, stK (k + 1) = hlen_succ k ▸
      (stK k).update A C ((uK k).ofLp 0) (fun j ↦ (uK k).ofLp j.succ) (pBarK k) (VK k) := by
    have heq_cast : ∀ {l l' : ℕ} (h : l' = l)
        (st₁ : BundleState 1 2 l) (st₂ : BundleState 1 2 l'),
        st₁.W = st₂.W →
        (∀ j : Fin l, st₁.P j = st₂.P (Fin.cast h.symm j)) →
        st₁.aBar = st₂.aBar →
        st₁.BBar = st₂.BBar →
        (∀ j : Fin l, st₁.aHat j = st₂.aHat (Fin.cast h.symm j)) →
        (∀ j : Fin l, st₁.BHat j = st₂.BHat (Fin.cast h.symm j)) →
        st₂ = h ▸ st₁ := by
      intro l l' h st₁ st₂ hW hP haBar hBBar haHat hBHat
      subst h
      exact (BundleState.ext hW (funext hP) haBar hBBar (funext haHat) (funext hBHat)).symm
    intro k
    cases k with
    | zero =>
      dsimp only [stK, uK, pBarK, VK]
      refine heq_cast (hlen_succ 0) _ st1 ?_ ?_ ?_ ?_ ?_ ?_
      · rw [BundleState.update_W]
        simp [st0, st1]
      · intro j
        rw [BundleState.update_P]
        refine Fin.addCases (motive := fun t ↦
          combineColumns (fun i ↦ st0.P (retainedIndexFun (Finset.univ \ ∅) i))
            (fun _ ↦ e0) t = st1.P (Fin.cast (hlen_succ 0).symm t)) ?_ ?_ j
        · exact fun i ↦ absurd i.2 (by simp)
        · intro i; rw [combineColumns_natAdd]
      · rw [BundleState.update_aBar]
        simp [st0, st1]
      · rw [BundleState.update_BBar]
        simp [st0, st1]
      · intro j
        rw [BundleState.update_aHat]
        refine Fin.addCases (motive := fun t ↦
          combineScalars (fun i ↦ st0.aHat (retainedIndexFun (Finset.univ \ ∅) i))
            (fun _ ↦ ⟪C, Matrix.SymmFrobenius.outerSelf e0⟫_ℝ) t =
            st1.aHat (Fin.cast (hlen_succ 0).symm t)) ?_ ?_ j
        · exact fun i ↦ absurd i.2 (by simp)
        · intro i; rw [combineScalars_natAdd]; exact hCe0
      · intro j
        rw [BundleState.update_BHat]
        refine Fin.addCases (motive := fun t ↦
          combineVectors (fun i ↦ st0.BHat (retainedIndexFun (Finset.univ \ ∅) i))
            (fun _ ↦ A (Matrix.SymmFrobenius.outerSelf e0)) t =
            st1.BHat (Fin.cast (hlen_succ 0).symm t)) ?_ ?_ j
        · exact fun i ↦ absurd i.2 (by simp)
        · intro i; rw [combineVectors_natAdd, houter_e0, hA_e00]
    | succ k =>
      dsimp only [stK, uK, pBarK, VK]
      have hupd : ∀ (hl : (1 : ℕ) = nextBundleLen (Finset.univ : Finset (Fin 1)) 1),
          st1 = hl ▸
            BundleState.update (m := 1) (n := 2) (l := 1) (rStar := 1)
              st1 A C ((WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp 0)
              (fun j ↦ (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp j.succ)
              Finset.univ (fun _ ↦ e0) := by
        intro hl
        have hden1 : (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp 0 +
            ∑ j ∈ (Finset.univ : Finset (Fin 1)),
              (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp j.succ = 1 := by
          simp
        refine heq_cast hl _ st1 ?_ ?_ ?_ ?_ ?_ ?_
        · rw [BundleState.update_W]
          simp [st1]
        · intro j
          rw [BundleState.update_P]
          refine Fin.addCases (motive := fun t ↦
            combineColumns (fun i ↦ st1.P (retainedIndexFun (Finset.univ \ Finset.univ) i))
              (fun _ ↦ e0) t = st1.P (Fin.cast hl.symm t)) ?_ ?_ j
          · intro i; exfalso; have h2 := i.2; simp at h2
          · intro i; rw [combineColumns_natAdd]
        · rw [BundleState.update_aBar]
          simp [st1]
        · rw [BundleState.update_BBar]
          simp [st1]
        · intro j
          rw [BundleState.update_aHat]
          refine Fin.addCases (motive := fun t ↦
            combineScalars (fun i ↦ st1.aHat (retainedIndexFun (Finset.univ \ Finset.univ) i))
              (fun _ ↦ ⟪C, Matrix.SymmFrobenius.outerSelf e0⟫_ℝ) t =
              st1.aHat (Fin.cast hl.symm t)) ?_ ?_ j
          · intro i; exfalso; have h2 := i.2; simp at h2
          · intro i; rw [combineScalars_natAdd]; exact hCe0
        · intro j
          rw [BundleState.update_BHat]
          refine Fin.addCases (motive := fun t ↦
            combineVectors (fun i ↦ st1.BHat (retainedIndexFun (Finset.univ \ Finset.univ) i))
              (fun _ ↦ A (Matrix.SymmFrobenius.outerSelf e0)) t =
              st1.BHat (Fin.cast hl.symm t)) ?_ ?_ j
          · intro i; exfalso; have h2 := i.2; simp at h2
          · intro i; rw [combineVectors_natAdd, houter_e0, hA_e00]
      exact hupd (hlen_succ (k + 1))
  have hAW_eq : A (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0) = WithLp.toLp 2 ![1] := hA_e00
  have hMaxEig_yStar : (A.adjoint yStar - C).toMatrix *ᵥ e0.ofLp =
      maxEig (A.adjoint yStar - C) • e0.ofLp := by
    have hadj0 : A.adjoint yStar = 0 := by
      rw [adjoint_sdpConstraintOp_apply]; simp [yStar]
    have hMC : (A.adjoint yStar - C).toMatrix =
        -(Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1).toMatrix := by
      rw [hadj0, zero_sub, map_neg]
    have hmax0 : maxEig (A.adjoint yStar - C) = 0 := by
      rw [hadj0, zero_sub, maxEig_neg_eq_neg_minEig]
      have hC_psd : C.toMatrix.PosSemidef :=
        Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 1
      have hmin_le := minEig_le_quadForm C e0
      have hquad0 : e0.ofLp ⬝ᵥ (C.toMatrix *ᵥ e0.ofLp) = 0 := by
        simp [e0, C, dotProduct, Matrix.mulVec, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      have hmin_ge : 0 ≤ minEig C := (posSemidef_iff_minEig_nonneg C).mp hC_psd
      rw [hquad0, he0_norm, one_pow, mul_one] at hmin_le
      linarith
    rw [hmax0, zero_smul, hMC]
    ext i; fin_cases i <;>
      simp [e0, Matrix.mulVec, dotProduct, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hz_eq : ∀ k : ℕ,
      zK (k + 1) = yK k + (1 : ℝ) • (b - polyhedralDataOp A (stK k).W (stK k).P (uK k)) := by
    intro k
    cases k with
    | zero =>
      dsimp only [zK, yK, stK, uK]
      have hB : polyhedralDataOp A st0.W st0.P (WithLp.toLp 2 ![2]) = WithLp.toLp 2 ![2] := by
        change (WithLp.toLp 2 (![2] : Fin 1 → ℝ)).ofLp 0 • A st0.W +
          ∑ j : Fin 0, _ = WithLp.toLp 2 ![2]
        ext i; fin_cases i; simp [st0, hAW_eq]
      rw [hB, one_smul]
      ext i; fin_cases i; simp [yStar, b]; norm_num
    | succ k =>
      dsimp only [zK, yK, stK, uK]
      have hy_eq : yK (k + 1) = yStar := rfl
      have hB : polyhedralDataOp A st1.W st1.P (WithLp.toLp 2 ![1, 0]) = WithLp.toLp 2 ![1] := by
        change (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp 0 • A st1.W +
          ∑ j : Fin 1, (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp j.succ •
            A (Matrix.SymmFrobenius.outerSelf (st1.P j)) = _
        simp [st1, hAW_eq]
      change yStar =
        yK (k + 1) + (1 : ℝ) • (b - polyhedralDataOp A st1.W st1.P (WithLp.toLp 2 ![1, 0]))
      rw [hy_eq, hB, one_smul]
      ext i; fin_cases i; simp [yStar, b]
  have hu_mem : ∀ k : ℕ, uK k ∈ simplexBall (lenK k + 1) 2 := fun k ↦ by
    cases k with
    | zero =>
      refine ⟨fun i ↦ by fin_cases i; norm_num [uK], by simp [uK]⟩
    | succ k =>
      change WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) ∈ simplexBall (1 + 1) 2
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, by simp⟩
  have hu_min : ∀ k : ℕ, ∀ u' ∈ simplexBall (lenK k + 1) 2,
      polyhedralQPObj A b C (stK k).W (stK k).P 1 0 (yK k) (uK k) ≤
        polyhedralQPObj A b C (stK k).W (stK k).P 1 0 (yK k) u' := by
    intro k u' hu'
    cases k with
    | zero =>
      dsimp only [stK, yK, uK]
      have hB : ∀ w : EuclideanSpace ℝ (Fin 1),
          polyhedralDataOp A st0.W st0.P w = w.ofLp 0 • WithLp.toLp 2 ![1] := fun w ↦ by
        change w.ofLp 0 • A st0.W + ∑ j : Fin 0, _ = _
        simp [st0, hAW_eq]
      have ha : polyhedralDataVec C st0.W st0.P = 0 := by
        ext i; fin_cases i
        change (polyhedralDataVec C st0.W st0.P).ofLp 0 = 0
        rw [polyhedralDataVec_zero]
        simp [st0, C, Matrix.SymmFrobenius.inner_symmSingle_self_right,
          Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      have hnorm1 : ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      have hQ : ∀ w : EuclideanSpace ℝ (Fin 1),
          polyhedralQPObj A b C st0.W st0.P 1 0 (WithLp.toLp 2 ![1]) w =
            (1 / 2) * w.ofLp 0 ^ 2 - 2 * w.ofLp 0 := fun w ↦ by
        rw [polyhedralQPObj_def, hB w, ha, inner_zero_left, zero_sub, zero_div, zero_mul, add_zero,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm1, mul_one,
          inner_smul_left, RCLike.conj_to_real]
        have h12 : WithLp.toLp 2 (![1] : Fin 1 → ℝ) + (1 : ℝ) • b = WithLp.toLp 2 ![2] := by
          ext i; fin_cases i; simp [b]; norm_num
        rw [h12]
        have hin : ⟪WithLp.toLp 2 (![1] : Fin 1 → ℝ), WithLp.toLp 2 (![2] : Fin 1 → ℝ)⟫_ℝ = 2 := by
          simp [PiLp.inner_apply]
        rw [hin]; ring
      change polyhedralQPObj A b C st0.W st0.P 1 0 (WithLp.toLp 2 ![1]) (WithLp.toLp 2 ![2]) ≤
        polyhedralQPObj A b C st0.W st0.P 1 0 (WithLp.toLp 2 ![1]) u'
      rw [hQ, hQ]
      have hu0 : (WithLp.toLp 2 (![2] : Fin 1 → ℝ)).ofLp 0 = 2 := by simp
      rw [hu0]
      nlinarith [sq_nonneg (u'.ofLp 0 - 2)]
    | succ k =>
      dsimp only [stK, yK, uK]
      have hB : ∀ w : EuclideanSpace ℝ (Fin 2),
          polyhedralDataOp A st1.W st1.P w = (w.ofLp 0 + w.ofLp 1) • WithLp.toLp 2 ![1] :=
        fun w ↦ by
          change w.ofLp 0 • A st1.W + ∑ j : Fin 1, w.ofLp j.succ •
            A (Matrix.SymmFrobenius.outerSelf (st1.P j)) = _
          simp [st1, houter_e0, hAW_eq, add_smul]
      have ha : polyhedralDataVec C st1.W st1.P = 0 := by
        ext i; fin_cases i
        · change (polyhedralDataVec C st1.W st1.P).ofLp 0 = 0
          rw [polyhedralDataVec_zero]
          simp [st1, C, Matrix.SymmFrobenius.inner_symmSingle_self_right,
            Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
        · change (polyhedralDataVec C st1.W st1.P).ofLp (0 : Fin 1).succ = 0
          rw [polyhedralDataVec_succ]
          exact hCe0
      have hnorm1 : ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      have hQ : ∀ w : EuclideanSpace ℝ (Fin 2),
          polyhedralQPObj A b C st1.W st1.P 1 0 yStar w =
            (1 / 2) * (w.ofLp 0 + w.ofLp 1) ^ 2 - (w.ofLp 0 + w.ofLp 1) := fun w ↦ by
        rw [polyhedralQPObj_def, hB w, ha, inner_zero_left, zero_sub, zero_div, zero_mul, add_zero,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm1, mul_one,
          inner_smul_left, RCLike.conj_to_real]
        have hy1 : yStar + (1 : ℝ) • b = WithLp.toLp 2 ![1] := by
          ext i; fin_cases i; simp [yStar, b]
        rw [hy1, real_inner_self_eq_norm_sq, hnorm1, mul_one]; ring
      let v' : EuclideanSpace ℝ (Fin 2) := u'
      have hv' : polyhedralQPObj A b C (stK (k + 1)).W (stK (k + 1)).P 1 0 (yK (k + 1)) u' =
          polyhedralQPObj A b C st1.W st1.P 1 0 yStar v' := rfl
      change polyhedralQPObj A b C st1.W st1.P 1 0 yStar (WithLp.toLp 2 ![1, 0]) ≤
        polyhedralQPObj A b C (stK (k + 1)).W (stK (k + 1)).P 1 0 (yK (k + 1)) u'
      rw [hv', hQ, hQ]
      have hu0 : (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp 0 = 1 := by simp
      have hu1 : (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp 1 = 0 := by simp
      rw [hu0, hu1]
      nlinarith [sq_nonneg ((v'.ofLp 0 + v'.ofLp 1) - 1)]
  have hstep_rule : ∀ k : ℕ,
      let model_k := lowerApproxModel A b C (stK k).W (stK k).P 2
      ((1 / 2 : ℝ) * (dualPenalty A b C 2 (yK k) - model_k (zK (k + 1))) ≤
          dualPenalty A b C 2 (yK k) - dualPenalty A b C 2 (zK (k + 1)) →
        yK (k + 1) = zK (k + 1)) ∧
      (¬ ((1 / 2 : ℝ) * (dualPenalty A b C 2 (yK k) - model_k (zK (k + 1))) ≤
          dualPenalty A b C 2 (yK k) - dualPenalty A b C 2 (zK (k + 1))) →
        yK (k + 1) = yK k) := by
    intro k
    have hFy_star : dualPenalty A b C 2 yStar = 0 := by
      have hadj0 : A.adjoint yStar = 0 := by rw [adjoint_sdpConstraintOp_apply]; simp [yStar]
      have hmax0 : maxEig (A.adjoint yStar - C) = 0 := by
        rw [hadj0, zero_sub, maxEig_neg_eq_neg_minEig]
        have hC_psd : C.toMatrix.PosSemidef :=
          Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 1
        have hmin_le := minEig_le_quadForm C e0
        have hquad0 : e0.ofLp ⬝ᵥ (C.toMatrix *ᵥ e0.ofLp) = 0 := by
          simp [e0, C, dotProduct, Matrix.mulVec, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
        have hmin_ge : 0 ≤ minEig C := (posSemidef_iff_minEig_nonneg C).mp hC_psd
        rw [hquad0, he0_norm, one_pow, mul_one] at hmin_le
        linarith
      rw [dualPenalty_def, maxEigPos_def, max_eq_right hmax0.le, mul_zero, add_zero]
      simp [yStar, PiLp.inner_apply]
    cases k with
    | zero =>
      have hF_y0 : dualPenalty A b C 2 (yK 0) = 1 := by
        have hy0_eq : yK 0 = WithLp.toLp 2 ![1] := rfl
        rw [hy0_eq]
        have hadj1 : A.adjoint (WithLp.toLp 2 (![1] : Fin 1 → ℝ)) - C =
            Matrix.SymmFrobenius.symmSingle 0 0 - Matrix.SymmFrobenius.symmSingle 1 1 := by
          rw [adjoint_sdpConstraintOp_apply]; simp [A0, C]
        have hmax1 : maxEig (A.adjoint (WithLp.toLp 2 (![1] : Fin 1 → ℝ)) - C) = 1 := by
          apply le_antisymm
          · obtain ⟨v, hv1, _, hvq⟩ :=
              exists_unit_eigenvector_maxEig (A.adjoint (WithLp.toLp 2 (![1] : Fin 1 → ℝ)) - C)
            rw [← hvq, hadj1]
            have hnorm_v : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
              have h := EuclideanSpace.norm_sq_eq v
              rw [hv1, one_pow] at h
              simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h.symm
            have hq : v.ofLp ⬝ᵥ ((Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 -
                  Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1).toMatrix *ᵥ v.ofLp) =
                v.ofLp 0 ^ 2 - v.ofLp 1 ^ 2 := by
              simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two,
                Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
              ring
            rw [hq]
            nlinarith [sq_nonneg (v.ofLp 1)]
          · have hq := quadForm_le_maxEig (A.adjoint (WithLp.toLp 2 (![1] : Fin 1 → ℝ)) - C) e0
            rw [he0_norm, one_pow, mul_one] at hq
            have h1 : e0.ofLp ⬝ᵥ ((A.adjoint (WithLp.toLp 2 (![1] : Fin 1 → ℝ)) - C).toMatrix *ᵥ
                e0.ofLp) = 1 := by
              rw [hadj1]
              simp [e0, dotProduct, Matrix.mulVec, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
            linarith [hq, h1]
        have hnorm1 : ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]; simp
        have hby1 : ⟪b, WithLp.toLp 2 (![1] : Fin 1 → ℝ)⟫_ℝ = 1 := by
          change ⟪WithLp.toLp 2 (![1] : Fin 1 → ℝ), WithLp.toLp 2 (![1] : Fin 1 → ℝ)⟫_ℝ = 1
          rw [real_inner_self_eq_norm_sq, hnorm1]
        rw [dualPenalty_def, maxEigPos_def, max_eq_left (by linarith), hmax1, hby1]
        norm_num
      have hmod_z1 : lowerApproxModel A b C (stK 0).W (stK 0).P 2 (zK 1) = 0 := by
        change lowerApproxModel A b C st0.W st0.P 2 yStar = 0
        rw [lowerApproxModel_def]
        have ha0 : polyhedralDataVec C st0.W st0.P = 0 := by
          ext i; fin_cases i
          change (polyhedralDataVec C st0.W st0.P).ofLp 0 = 0
          rw [polyhedralDataVec_zero]
          simp [st0, C, Matrix.SymmFrobenius.inner_symmSingle_self_right,
            Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
        have hy0 : yStar = 0 := by ext i; fin_cases i; simp [yStar]
        have him : (fun u : EuclideanSpace ℝ (Fin 1) ↦
            ⟪polyhedralDataOp A st0.W st0.P u, yStar⟫_ℝ -
              ⟪polyhedralDataVec C st0.W st0.P, u⟫_ℝ) '' simplexBall 1 2 = {0} := by
          ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
          constructor
          · rintro ⟨u, _, rfl⟩
            rw [ha0, inner_zero_left, sub_zero, hy0, inner_zero_right]
          · intro hr
            refine ⟨0, ⟨fun _ ↦ le_rfl, by simp⟩, ?_⟩
            simp [hr]
        rw [him, csSup_singleton, hy0, inner_zero_right, neg_zero, zero_add]
      refine ⟨fun _ ↦ by simp [yK, zK], fun hnot ↦ ?_⟩
      exfalso; apply hnot
      change (1 / 2 : ℝ) * (dualPenalty A b C 2 (yK 0) -
          lowerApproxModel A b C (stK 0).W (stK 0).P 2 (zK 1)) ≤
        dualPenalty A b C 2 (yK 0) - dualPenalty A b C 2 (zK 1)
      rw [hF_y0, hmod_z1]
      change (1 / 2 : ℝ) * (1 - 0) ≤ 1 - dualPenalty A b C 2 yStar
      rw [hFy_star]
      norm_num
    | succ k =>
      have hmod_eq : lowerApproxModel A b C (stK (k + 1)).W (stK (k + 1)).P 2 (zK (k + 2)) = 0 := by
        change lowerApproxModel A b C st1.W st1.P 2 yStar = 0
        rw [lowerApproxModel_def]
        have hCst1 : ⟪C, st1.W⟫_ℝ = 0 := by
          simp [st1, C, Matrix.SymmFrobenius.inner_symmSingle_self_right,
            Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
        have ha0 : polyhedralDataVec C st1.W st1.P = 0 := by
          ext i; fin_cases i
          · change (polyhedralDataVec C st1.W st1.P).ofLp 0 = 0
            rw [polyhedralDataVec_zero]; exact hCst1
          · change (polyhedralDataVec C st1.W st1.P).ofLp (0 : Fin 1).succ = 0
            rw [polyhedralDataVec_succ]; exact hCe0
        have hy0 : yStar = 0 := by ext i; fin_cases i; simp [yStar]
        have him : (fun u : EuclideanSpace ℝ (Fin 2) ↦
            ⟪polyhedralDataOp A st1.W st1.P u, yStar⟫_ℝ -
              ⟪polyhedralDataVec C st1.W st1.P, u⟫_ℝ) '' simplexBall 2 2 = {0} := by
          ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
          constructor
          · rintro ⟨u, _, rfl⟩
            rw [ha0, inner_zero_left, sub_zero, hy0, inner_zero_right]
          · intro hr
            refine ⟨0, ⟨fun _ ↦ le_rfl, by simp⟩, ?_⟩
            simp [hr]
        rw [him, csSup_singleton, hy0, inner_zero_right, neg_zero, zero_add]
      refine ⟨fun _ ↦ by simp [yK, zK], fun hnot ↦ ?_⟩
      exfalso; apply hnot
      change (1 / 2 : ℝ) * (dualPenalty A b C 2 (yK (k + 1)) -
          lowerApproxModel A b C (stK (k + 1)).W (stK (k + 1)).P 2 (zK (k + 2))) ≤
        dualPenalty A b C 2 (yK (k + 1)) - dualPenalty A b C 2 (zK (k + 2))
      rw [hmod_eq]
      change (1 / 2 : ℝ) * (dualPenalty A b C 2 yStar - 0) ≤
        dualPenalty A b C 2 yStar - dualPenalty A b C 2 yStar
      rw [hFy_star]
      norm_num
  let tr : PolyhedralBundleTrace 1 2 1 A b C 2 1 (1 / 2) :=
    { y := yK
      z := zK
      len := lenK
      st := stK
      u := uK
      pBar := pBarK
      V := VK
      st0_consistent := hst0
      u_mem := hu_mem
      u_min := hu_min
      z_succ_eq := hz_eq
      V_norm := fun _ _ ↦ he0_norm.le
      V_maxEig := fun k ↦ ⟨0, he0_norm, by simpa [zK] using hMaxEig_yStar⟩
      len_succ := hlen_succ
      st_succ := hst_succ
      step_rule := hstep_rule }
  have hP : HasPrimalSlater A b := by
    let X₀ : Matrix.SymmFrobenius (Fin 2) :=
      Matrix.SymmFrobenius.symmSingle 0 0 + Matrix.SymmFrobenius.symmSingle 1 1
    refine ⟨X₀, ?_, ?_⟩
    · ext i; fin_cases i
      change (sdpConstraintOp ![A0] X₀).ofLp 0 = b.ofLp 0
      rw [sdpConstraintOp_apply, Matrix.cons_val_fin_one, inner_add_right,
        Matrix.SymmFrobenius.inner_symmSingle_self_left,
        Matrix.SymmFrobenius.inner_symmSingle_self_right]
      simp [A0, b, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    · have hX₀ : X₀.toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [X₀, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      rw [hX₀]
      exact Matrix.PosDef.one
  have hD_slater : HasDualSlater A C := by
    let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    refine ⟨y₀, sdpSlack A C y₀, rfl, ?_⟩
    have hS₀ : (sdpSlack A C y₀).toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [sdpSlack_def, adjoint_sdpConstraintOp_apply]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [y₀, A0, C, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    rw [hS₀]
    exact Matrix.PosDef.one
  have hρ : ∀ XStar : Matrix.SymmFrobenius (Fin 2),
      IsPrimalOptimal A b C XStar → XStar.toMatrix.trace < 2 := by
    intro XStar hXopt
    have h00 : XStar.toMatrix 0 0 = 1 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hXopt.1.1
      change (sdpConstraintOp ![A0] XStar).ofLp 0 = b.ofLp 0 at h
      rw [sdpConstraintOp_apply, Matrix.cons_val_fin_one,
        Matrix.SymmFrobenius.inner_symmSingle_self_left] at h
      simpa [A0, b] using h
    have h11 : XStar.toMatrix 1 1 = 0 := by
      have hfeas : IsPrimalFeasible A b (Matrix.SymmFrobenius.symmSingle 0 0) := by
        refine ⟨?_, Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 0⟩
        exact hA_e00
      have hle := hXopt.2 _ hfeas
      rw [Matrix.SymmFrobenius.inner_symmSingle_self_left,
        Matrix.SymmFrobenius.inner_symmSingle_self_left] at hle
      have h00_00 : (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0).toMatrix 1 1 = 0 := by
        simp [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      rw [h00_00] at hle
      have h11_nn : 0 ≤ XStar.toMatrix 1 1 := hXopt.1.2.diag_nonneg
      linarith
    have htr : XStar.toMatrix.trace = 1 := by simp [Matrix.trace, Fin.sum_univ_two, h00, h11]
    linarith
  have hyOpt : IsDualOptimal A b C yStar (sdpSlack A C yStar) := by
    refine ⟨⟨rfl, ?_⟩, fun y' S' hfeas' ↦ ?_⟩
    · have hS_eq : (sdpSlack A C yStar).toMatrix = C.toMatrix := by
        rw [sdpSlack_def, adjoint_sdpConstraintOp_apply]
        ext i j; fin_cases i <;> fin_cases j <;> simp [yStar, A0, C]
      rw [hS_eq]
      exact Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 1
    · have hadj : (sdpSlack A C y').toMatrix 0 0 = -y'.ofLp 0 := by
        rw [sdpSlack_def, adjoint_sdpConstraintOp_apply]
        simp [A0, C, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      have h00_nn : 0 ≤ (sdpSlack A C y').toMatrix 0 0 := by
        rw [hfeas'.1] at *; exact (hfeas'.1 ▸ hfeas'.2).diag_nonneg
      have hy'0 : y'.ofLp 0 ≤ 0 := by linarith
      simp [b, yStar, PiLp.inner_apply, hy'0]
  have hdist : ∀ k : ℕ,
      Metric.infDist (tr.y k) {y | dualPenalty A b C 2 y = dualPenalty A b C 2 yStar} ≤ 1 := by
    intro k
    have hmem : yStar ∈ {y | dualPenalty A b C 2 y = dualPenalty A b C 2 yStar} := rfl
    have hle := Metric.infDist_le_dist_of_mem (x := tr.y k) hmem
    refine hle.trans ?_
    cases k with
    | zero =>
      have hd : dist (tr.y 0) yStar = 1 := by
        change dist (WithLp.toLp 2 (![1] : Fin 1 → ℝ)) (WithLp.toLp 2 (![0] : Fin 1 → ℝ)) = 1
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        simp
      linarith
    | succ k =>
      have hd : dist (tr.y (k + 1)) yStar = 0 := by
        change dist yStar yStar = 0
        exact dist_self _
      linarith
  refine ⟨tr, rfl, rfl,
    polyhedralBundle_isProximalBundleSeq (by norm_num) (by norm_num) tr,
    polyhedralBundle_asymptotic_complexity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      zero_le_one hP hD_slater hρ tr hyOpt hdist⟩

end Witness

end Papers.arxiv_2510_12374
