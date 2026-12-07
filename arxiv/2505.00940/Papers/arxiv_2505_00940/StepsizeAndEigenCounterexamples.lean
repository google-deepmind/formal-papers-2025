module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00940.DualSubgradient
public import Papers.arxiv_2505_00940.MirrorProxStablePCA

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Step-Size, von Neumann Equality, and Eigenvalue-Collision Counterexamples (`arXiv:2505.00940v3`)

This module provides self-contained counterexamples on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers, proved under standard Lean axioms, for the step-size, trace-equality, and
eigenvalue-collision discrepancies documented in `Papers/arxiv-2505.00940/README.md`
(`## Formalization Notes`):

1. **Inverted $\log(d/k)$ step-size factor**: `erratum_thm1_literal_stepsize_counterexample`
   evaluates the Mirror-Prox algorithm at $L = 2, d = 1024, k = 1, T = 43$ on genuine empirical
   second-moment matrices $\widehat{\Sigma}^{(1)} = \widehat{\Sigma}^{(2)} = \mathrm{Diag}(1, 0,
   \dots, 0)$ under the literal step-size formula placing $\log(d/k)$ in the denominator of $\eta$,
   showing that both the Fantope optimality gap and the primal-dual gap strictly exceed the claimed
   $\frac{8 \hat{\rho}_{\max} k \sqrt{k \log(d/k) \log L}}{T}$ bound.
2. **Equality condition in the symmetric von Neumann trace inequality**:
   `erratum_vonNeumann_trace_eq_comm_counterexample` exhibits commuting diagonal symmetric
   $3 \times 3$ matrices $A = \mathrm{Diag}(2, 1, 0)$ and $B = \mathrm{Diag}(1, 2, 0)$ that are
   simultaneously diagonalizable in the standard orthonormal basis yet satisfy strict inequalities
   in both the lower and upper trace bounds.
3. **Converse nondifferentiability claim at eigenvalue collisions**:
   `erratum_eigenvalue_collision_differentiable_counterexample` exhibits distinct positive-definite
   source matrices $\Sigma^{(1)} = I_3, \Sigma^{(2)} = 2 I_3$ at $L = 2, d = 3, k = 1$ where
   $\lambda_1(\Sigma(\omega)) = \lambda_2(\Sigma(\omega))$ and multiple Fantope maximizers occur at
   every $\omega \in \Delta^2$, yet $\phi(\omega) = \omega_1 + 2\omega_2$ is Fréchet differentiable
   everywhere with singleton subdifferential $\{(1, 2)\}$.

## Main declarations

- `Papers.«arxiv-2505.00940».erratum_thm1_literal_stepsize_counterexample`
- `Papers.«arxiv-2505.00940».erratum_vonNeumann_trace_eq_comm_counterexample`
- `Papers.«arxiv-2505.00940».erratum_eigenvalue_collision_differentiable_counterexample`

## Source correspondence

- `main.tex` and `Papers/arxiv-2505.00940/README.md`
  (`## Formalization Notes`):
  - Section 4.1, Theorem 1 (`\label{thm: conv rates alg}`), Appendix B.2, Theorem 7
    (`\label{thm: conv rates alg saddle}`), Appendix B.8:
    `erratum_thm1_literal_stepsize_counterexample`.
  - Appendix B.1 (`\label{lemma: trace inequality}`):
    `erratum_vonNeumann_trace_eq_comm_counterexample`.
  - Appendix C.1 (`\label{proof of lemma: eigenvalue function}`):
    `erratum_eigenvalue_collision_differentiable_counterexample`.
-/

public section

namespace Papers.arxiv_2505_00940

open Finset Real Set
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Inverted $\log(d/k)$ Step-Size Counterexample -/

private noncomputable def rankOneCoord0 (d : ℕ) [NeZero d] : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (Pi.single (0 : Fin d) (1 : ℝ))

private lemma empiricalCov_single_coord0_eq :
    empiricalCov (fun _ : Fin 1 ↦ fun _ : Unit ↦ Pi.single (0 : Fin 1024) (1 : ℝ)) () =
      rankOneCoord0 1024 := by
  ext a b
  rw [empiricalCov_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Nat.cast_one, inv_one, one_mul, rankOneCoord0]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = 0
    · subst ha; simp
    · simp [ha]
  · by_cases ha : a = 0
    · subst ha
      simp [hab, Ne.symm hab]
    · simp [hab, ha]

/-- Spectral norm of a rank-one nonnegative diagonal matrix `Matrix.diagonal (Pi.single j c)`. -/
theorem spectralNorm_diagonal_single_nonneg {d : ℕ} (j : Fin d) {c : ℝ} (hc : 0 ≤ c) :
    Matrix.spectralNorm (Matrix.diagonal (Pi.single j c)) = c := by
  refine le_antisymm ?_ ?_
  · refine (Matrix.spectralNorm_le_iff hc).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))).mp ?_
    have hnorm_sq :
        ‖(Matrix.diagonal (Pi.single j c)).toEuclideanLin x‖ ^ 2 = (c * x.ofLp j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j]
      · have hcoord :
            ((Matrix.diagonal (Pi.single j c)).toEuclideanLin x).ofLp j = c * x.ofLp j := by
          change (Matrix.diagonal (Pi.single j c) *ᵥ x.ofLp) j = c * x.ofLp j
          simp [Matrix.mulVec_diagonal]
        rw [hcoord, Real.norm_eq_abs, sq_abs]
      · intro r _ hrj
        have hcoord :
            ((Matrix.diagonal (Pi.single j c)).toEuclideanLin x).ofLp r = 0 := by
          change (Matrix.diagonal (Pi.single j c) *ᵥ x.ofLp) r = 0
          simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hrj]
        simp [hcoord]
      · simp
    have hxj : (x.ofLp j) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hj_sq : (x.ofLp j) ^ 2 = ‖x.ofLp j‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      rw [hj_sq]
      exact Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖x.ofLp r‖) (Finset.mem_univ j)
    rw [hnorm_sq, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left hxj (sq_nonneg c)
  · let e : Fin d → ℝ := Pi.single j 1
    have hv : dotProduct e e ≤ 1 := by
      simp [e, dotProduct, Pi.single_apply]
    have hle := abs_dotProduct_mulVec_le_spectralNorm (Matrix.diagonal (Pi.single j c)) hv
    have hquad : dotProduct e (Matrix.diagonal (Pi.single j c) *ᵥ e) = c := by
      rw [dotProduct, Finset.sum_eq_single j]
      · simp [e, Matrix.mulVec_diagonal]
      · intro r _ hrj
        simp [e, Matrix.mulVec_diagonal, Pi.single_eq_of_ne hrj]
      · simp
    rwa [hquad, abs_of_nonneg hc] at hle

/-- Trace inner product of `Matrix.diagonal (Pi.single j c)` with any matrix `M`. -/
theorem traceInner_diagonal_single_left {d : ℕ} (j : Fin d) (c : ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    traceInner (Matrix.diagonal (Pi.single j c)) M = c * M j j := by
  rw [traceInner_apply, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [Matrix.diagonal_apply_ne _ hbj.symm]
    · simp
  · intro a _ haj
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hab : a = b
    · subst hab
      simp [Pi.single_eq_of_ne haj]
    · simp [Matrix.diagonal_apply_ne _ hab]
  · simp

private noncomputable def diagExp1024 (s : ℝ) : Matrix (Fin 1024) (Fin 1024) ℝ :=
  Matrix.diagonal fun j : Fin 1024 ↦
    if j = 0 then Real.exp s / (Real.exp s + 1023) else 1 / (Real.exp s + 1023)

private lemma diagExp1024_zero : diagExp1024 0 = initFantopeMatrix 1024 1 := by
  ext i j
  rw [diagExp1024, initFantopeMatrix_def]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i = 0 <;> simp [hi0] <;> norm_num
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private lemma cfc_diagonal_real {d : ℕ} (v : Fin d → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal v) = Matrix.diagonal (fun j ↦ f (v j)) := by
  have hD : (Matrix.diagonal v).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    exact Matrix.isSymm_diagonal v
  ext i j
  let e : Fin d → ℝ := Pi.single j 1
  let ej : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 e
  have hej : (Matrix.diagonal v).toEuclideanLin ej = v j • ej := by
    ext r
    change (Matrix.diagonal v *ᵥ e) r = v j * e r
    rw [Matrix.mulVec_diagonal]
    by_cases hrj : r = j
    · subst hrj; simp [e]
    · simp [e, Pi.single_eq_of_ne hrj]
  have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f hej
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) hcfc
  change (cfc f (Matrix.diagonal v) *ᵥ e) i = f (v j) * e i at hcoord
  have hlhs : (cfc f (Matrix.diagonal v) *ᵥ e) i = cfc f (Matrix.diagonal v) i j := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [e]
    · intro r _ hrj
      simp [e, Pi.single_eq_of_ne hrj]
    · simp
  rw [hlhs] at hcoord
  by_cases hij : i = j
  · subst hij
    simpa [e] using hcoord
  · simpa [e, Pi.single_eq_of_ne hij, Matrix.diagonal_apply_ne _ hij] using hcoord

private lemma card_univ_erase_zero_1024 :
    ((Finset.univ.erase (0 : Fin 1024)).card : ℝ) = 1023 := by
  have hcard : (Finset.univ.erase (0 : Fin 1024)).card = 1023 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  exact_mod_cast hcard

private lemma fantopeMirrorFromDual_diagExp1024 {s η : ℝ} (hs : 0 ≤ s) (hη : 0 ≤ η) :
    fantopeMirrorFromDual 1 (cfc Real.log (diagExp1024 s) + η • rankOneCoord0 1024) =
      diagExp1024 (s + η) := by
  let den0 : ℝ := Real.exp s + 1023
  let den1 : ℝ := Real.exp (s + η) + 1023
  have hden0 : 0 < den0 := by dsimp [den0]; positivity
  have hden1 : 0 < den1 := by dsimp [den1]; positivity
  let lam : Fin 1024 → ℝ := fun j ↦ (if j = 0 then s + η else 0) - Real.log den0
  let A : Matrix (Fin 1024) (Fin 1024) ℝ :=
    cfc Real.log (diagExp1024 s) + η • rankOneCoord0 1024
  have hA_eq : A = Matrix.diagonal lam := by
    dsimp [A, diagExp1024, rankOneCoord0, lam]
    rw [cfc_diagonal_real]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i = 0
      · subst hi0
        simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
          Pi.single_eq_same, smul_eq_mul, mul_one, ↓reduceIte]
        rw [Real.log_div (Real.exp_pos s).ne' hden0.ne', Real.log_exp]
        ring
      · simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
          Pi.single_eq_of_ne hi0, smul_eq_mul, mul_zero, add_zero, hi0, ↓reduceIte]
        rw [Real.log_div one_ne_zero hden0.ne', Real.log_one]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hanti : Antitone lam := by
    intro i j hij
    dsimp [lam]
    by_cases hi0 : i = 0
    · by_cases hj0 : j = 0 <;> simp [hi0, hj0]
      linarith
    · have hj0 : j ≠ 0 := by
        intro hj
        apply hi0
        exact Fin.le_zero_iff.mp (hj ▸ hij)
      simp [hi0, hj0]
  have heig : Matrix.IsSortedEigenDecomp A lam 1 := by
    refine ⟨Submonoid.one_mem _, hanti, ?_⟩
    rw [hA_eq, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  let ν : ℝ := Real.log den0 - Real.log den1
  have hexp_j : ∀ j : Fin 1024,
      Real.exp (lam j + ν) =
        if j = 0 then Real.exp (s + η) / den1 else 1 / den1 := fun j ↦ by
    by_cases hj0 : j = 0
    · subst hj0
      simp only [lam, ν, ↓reduceIte]
      have hrew : s + η - Real.log den0 + (Real.log den0 - Real.log den1) =
          (s + η) - Real.log den1 := by ring
      rw [hrew, Real.exp_sub, Real.exp_log hden1]
    · simp only [lam, ν, hj0, ↓reduceIte]
      have hrew : 0 - Real.log den0 + (Real.log den0 - Real.log den1) = -Real.log den1 := by ring
      rw [hrew, Real.exp_neg, Real.exp_log hden1, one_div]
  have hmin_j : ∀ j : Fin 1024,
      min (Real.exp (lam j + ν)) 1 = Real.exp (lam j + ν) := fun j ↦ by
    refine min_eq_left ?_
    rw [hexp_j j]
    split_ifs
    · exact (div_le_one hden1).mpr (by dsimp [den1]; linarith)
    · exact (div_le_one hden1).mpr (by dsimp [den1]; linarith [Real.exp_pos (s + η)])
  have hclip : fantopeClippedSum lam ν = ((1 : ℕ) : ℝ) := by
    rw [fantopeClippedSum_def, Nat.cast_one]
    simp_rw [hmin_j, hexp_j]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 1024))]
    have herase : ∑ x ∈ Finset.univ.erase (0 : Fin 1024),
        (if x = 0 then Real.exp (s + η) / den1 else 1 / den1) = 1023 * (1 / den1) := by
      have hcongr : ∀ x ∈ Finset.univ.erase (0 : Fin 1024),
          (if x = 0 then Real.exp (s + η) / den1 else 1 / den1) = 1 / den1 := by
        intro x hx
        simp [(Finset.mem_erase.mp hx).1]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, card_univ_erase_zero_1024]
    simp only [↓reduceIte, herase]
    dsimp [den1]
    field_simp [hden1.ne']
  have hspec := fantopeMirrorFromDual_eq_sortedEigenDecomp Nat.zero_lt_one (by decide : 1 ≤ 1024)
    heig
  have hν_eq : fantopeMirrorThreshold 1 A = ν := by
    rw [hspec.2.2 (by decide : 1 < 1024)]
    exact (fantopeThresholdNu_eq_of_eq Nat.zero_lt_one (by decide : 1 < 1024) lam hclip).symm
  rw [hspec.1, hν_eq, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, hmin_j i, hexp_j i]
    simp [diagExp1024, den1]
  · simp [Matrix.diagonal_apply_ne _ hij, diagExp1024]

private lemma weightedCov_const_of_mem_probSimplex {L d : ℕ} (M₀ : Matrix (Fin d) (Fin d) ℝ)
    {ω : Fin L → ℝ} (hω : ω ∈ probSimplex L) :
    weightedCov (fun _ : Fin L ↦ M₀) ω = M₀ := by
  have hsum : ∑ l : Fin L, ω l = 1 := (mem_probSimplex_iff_coords.mp hω).2
  ext i j
  simp [← Finset.sum_mul, hsum]

/-- For `k ≤ d`, the canonical top-`k` coordinate projector `topKDiag d k` lies in `fantope d k`. -/
theorem topKDiag_mem_fantope {d k : ℕ} (hkd : k ≤ d) :
    topKDiag d k ∈ fantope d k := by
  have h := topKProjector_mem_rankKProjectors hkd
    (Submonoid.one_mem (Matrix.orthogonalGroup (Fin d) ℝ))
  rw [topKProjector_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h
  exact rankKProjectors_subset_fantope d k h

private lemma stablePcaZSeq_and_WSeq_const_coord0 {ηM : ℝ} (hηM : 0 ≤ ηM) (ηω : ℝ) :
    ∀ t : ℕ,
      (stablePcaZSeq (fun _ : Fin 2 ↦ rankOneCoord0 1024) 1 ηM ηω t).1 =
          diagExp1024 ((t : ℝ) * ηM) ∧
        (stablePcaWSeq (fun _ : Fin 2 ↦ rankOneCoord0 1024) 1 ηM ηω t).1 =
          diagExp1024 (((t : ℝ) + 1) * ηM) := by
  let S : Fin 2 → Matrix (Fin 1024) (Fin 1024) ℝ := fun _ ↦ rankOneCoord0 1024
  have hZ : ∀ t : ℕ, (stablePcaZSeq S 1 ηM ηω t).1 = diagExp1024 ((t : ℝ) * ηM) := by
    intro t
    induction t with
    | zero =>
      simp [stablePcaZSeq_zero, diagExp1024_zero]
    | succ t ih =>
      have hωw : (stablePcaWSeq S 1 ηM ηω t).2 ∈ probSimplex 2 :=
        posProbSimplex_subset_probSimplex 2
          (stablePcaWSeq_snd_mem_posProbSimplex (by decide) S 1 ηM ηω t)
      rw [stablePcaZSeq_succ_fst_eq, ih, weightedCov_const_of_mem_probSimplex _ hωw,
        fantopeMirrorFromDual_diagExp1024 (mul_nonneg (Nat.cast_nonneg t) hηM) hηM]
      push_cast
      ring_nf
  intro t
  refine ⟨hZ t, ?_⟩
  have hωz : (stablePcaZSeq S 1 ηM ηω t).2 ∈ probSimplex 2 :=
    posProbSimplex_subset_probSimplex 2
      (stablePcaZSeq_snd_mem_posProbSimplex (by decide) S 1 ηM ηω t)
  rw [stablePcaWSeq_fst_eq, hZ t, weightedCov_const_of_mem_probSimplex _ hωz,
    fantopeMirrorFromDual_diagExp1024 (mul_nonneg (Nat.cast_nonneg t) hηM) hηM]
  ring_nf

/-- **Counterexample to the literal $\log(d/k)$-denominator step-size display**:
at $L = 2$, $d = 1024$, $k = 1$, and $T = 43$, on the positive-semidefinite empirical
second-moment matrices $\widehat{\Sigma}^{(1)} = \widehat{\Sigma}^{(2)} = \mathrm{Diag}(1, 0,
\dots, 0)$ with $\hat{\rho}_{\max} = 1$, running the Mirror-Prox algorithm with the literal step
sizes $\eta_{\mathrm{lit}} = \frac{1}{4\hat{\rho}_{\max}}\sqrt{\frac{\log L}{k \log(d/k)}}$,
$\eta_M = \eta_{\mathrm{lit}} / \log L$, and $\eta_\omega = \eta_{\mathrm{lit}} / (k \log(d/k))$
yields both a Fantope optimality gap and a primal-dual saddle gap strictly larger than
$\frac{8 \hat{\rho}_{\max} k \sqrt{k \log(d/k) \log L}}{T}$. -/
theorem erratum_thm1_literal_stepsize_counterexample :
    let SigmaHat : Fin 2 → Matrix (Fin 1024) (Fin 1024) ℝ :=
      fun _ ↦ empiricalCov (fun _ : Fin 1 ↦ fun _ : Unit ↦ Pi.single (0 : Fin 1024) (1 : ℝ)) ()
    let η_lit := (1 / (4 * maxSourceOpNorm SigmaHat)) *
      Real.sqrt (Real.log (2 : ℝ) / ((1 : ℝ) * Real.log ((1024 : ℝ) / (1 : ℝ))))
    let ηM_lit := η_lit / Real.log (2 : ℝ)
    let ηω_lit := η_lit / ((1 : ℝ) * Real.log ((1024 : ℝ) / (1 : ℝ)))
    let Mhat := stablePcaAvgM SigmaHat 1 ηM_lit ηω_lit 43
    let ωhat := stablePcaAvgOmega SigmaHat 1 ηM_lit ηω_lit 43
    let ε_claimed := 8 * maxSourceOpNorm SigmaHat * (1 : ℝ) *
      Real.sqrt ((1 : ℝ) * Real.log ((1024 : ℝ) / (1 : ℝ)) * Real.log (2 : ℝ)) / (43 : ℝ)
    (∀ l : Fin 2, (SigmaHat l).PosSemidef) ∧
      maxSourceOpNorm SigmaHat = 1 ∧
      ε_claimed <
        (⨆ M : fantope 1024 1, worstCaseExplainedVar SigmaHat M.1) -
          worstCaseExplainedVar SigmaHat Mhat ∧
      ε_claimed <
        (⨆ M : fantope 1024 1, traceInner (weightedCov SigmaHat ωhat) M.1) -
          (⨅ ω : probSimplex 2, traceInner (weightedCov SigmaHat ω.1) Mhat) := by
  intro SigmaHat η_lit ηM_lit ηω_lit Mhat ωhat ε_claimed
  have hS_eq : SigmaHat = fun _ : Fin 2 ↦ rankOneCoord0 1024 := by
    ext l a b
    dsimp [SigmaHat]
    rw [empiricalCov_single_coord0_eq]
  have hpsd : ∀ l : Fin 2, (SigmaHat l).PosSemidef := fun _ ↦ posSemidef_empiricalCov _ ()
  have hop_each : ∀ l : Fin 2, Matrix.spectralNorm (SigmaHat l) = 1 := fun l ↦ by
    rw [hS_eq]
    exact spectralNorm_diagonal_single_nonneg 0 zero_le_one
  have hρ : maxSourceOpNorm SigmaHat = 1 := by
    rw [maxSourceOpNorm_def]
    simp [hop_each]
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.7 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log (2 : ℝ) := by linarith
  have hlog1024 : Real.log ((1024 : ℝ) / (1 : ℝ)) = 10 * Real.log (2 : ℝ) := by
    rw [div_one, show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hsqrt10_gt : (3.16 : ℝ) < Real.sqrt 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.16)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt10_lt : Real.sqrt 10 < (3.2 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt10_pos : 0 < Real.sqrt 10 := by linarith
  have hη_eq : η_lit = 1 / (4 * Real.sqrt 10) := by
    dsimp [η_lit]
    rw [hρ, mul_one, one_mul, hlog1024]
    have hdiv : Real.log (2 : ℝ) / (10 * Real.log (2 : ℝ)) = 1 / 10 := by
      field_simp [hlog2_pos.ne']
    rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one]
    ring
  have hηM_eq : ηM_lit = 1 / (4 * Real.sqrt 10 * Real.log 2) := by
    dsimp [ηM_lit]
    rw [hη_eq, div_div]
  have hηM_nn : 0 ≤ ηM_lit := by
    rw [hηM_eq]
    positivity
  have h43_ηM_lt : 43 * ηM_lit < 5 := by
    rw [hηM_eq]
    have hden_gt : (43 : ℝ) / 5 < 4 * Real.sqrt 10 * Real.log 2 := by
      nlinarith [hsqrt10_gt, hlog2_gt]
    have hden_pos : 0 < 4 * Real.sqrt 10 * Real.log 2 := by positivity
    rw [mul_one_div, div_lt_iff₀ hden_pos]
    linarith
  have hexp5_lt : Real.exp 5 < 243 := by
    have hexp1_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hpow : Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    calc (Real.exp 1) ^ (5 : ℕ) < (3 : ℝ) ^ (5 : ℕ) :=
          pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by decide)
      _ = 243 := by norm_num
  have hW00_lt : ∀ t ∈ Finset.range 43,
      (stablePcaWSeq SigmaHat 1 ηM_lit ηω_lit t).1 0 0 < 1 / 4 := by
    intro t ht
    have ht_lt : t < 43 := Finset.mem_range.mp ht
    have ht1_le : (t : ℝ) + 1 ≤ 43 := by exact_mod_cast Nat.succ_le_of_lt ht_lt
    have hs_lt5 : ((t : ℝ) + 1) * ηM_lit < 5 := by
      have hle : ((t : ℝ) + 1) * ηM_lit ≤ 43 * ηM_lit :=
        mul_le_mul_of_nonneg_right ht1_le hηM_nn
      linarith
    have hexp_lt : Real.exp (((t : ℝ) + 1) * ηM_lit) < 243 :=
      (Real.exp_lt_exp.mpr hs_lt5).trans hexp5_lt
    have hW_eq : (stablePcaWSeq SigmaHat 1 ηM_lit ηω_lit t).1 =
        diagExp1024 (((t : ℝ) + 1) * ηM_lit) := by
      rw [hS_eq]
      exact (stablePcaZSeq_and_WSeq_const_coord0 hηM_nn ηω_lit t).2
    rw [hW_eq, diagExp1024, Matrix.diagonal_apply_eq]
    simp only [↓reduceIte]
    have hden_pos : 0 < Real.exp (((t : ℝ) + 1) * ηM_lit) + 1023 := by positivity
    rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hMhat00_lt : Mhat 0 0 < 1 / 4 := by
    have hsum_lt : (∑ t ∈ Finset.range 43,
        (stablePcaWSeq SigmaHat 1 ηM_lit ηω_lit t).1 0 0) < 43 * (1 / 4 : ℝ) := by
      calc (∑ t ∈ Finset.range 43, (stablePcaWSeq SigmaHat 1 ηM_lit ηω_lit t).1 0 0)
        _ < ∑ _t ∈ Finset.range 43, (1 / 4 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by decide)) hW00_lt
        _ = 43 * (1 / 4 : ℝ) := by simp
    have hM_entry : Mhat 0 0 =
        (43 : ℝ)⁻¹ * ∑ t ∈ Finset.range 43,
          (stablePcaWSeq SigmaHat 1 ηM_lit ηω_lit t).1 0 0 := by
      dsimp [Mhat]
      rw [stablePcaAvgM_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      norm_num
    rw [hM_entry]
    linarith
  have hwc_eq : ∀ M : Matrix (Fin 1024) (Fin 1024) ℝ,
      worstCaseExplainedVar SigmaHat M = M 0 0 := fun M ↦ by
    rw [worstCaseExplainedVar_def, hS_eq]
    have hconst : (fun l : Fin 2 ↦ traceInner (rankOneCoord0 1024) M) = fun _ ↦ M 0 0 := by
      ext l
      rw [rankOneCoord0, traceInner_diagonal_single_left, one_mul]
    rw [hconst, ciInf_const]
  have hE00_fan : topKDiag 1024 1 ∈ fantope 1024 1 := topKDiag_mem_fantope (by decide)
  have hbdd_M00 : BddAbove (Set.range fun M : fantope 1024 1 ↦ M.1 0 0) :=
    ⟨1, by rintro _ ⟨M, rfl⟩; exact diag_le_one_of_mem_fantope M.2 0⟩
  have hsup_eq : (⨆ M : fantope 1024 1, M.1 0 0) = 1 := by
    have : Nonempty (fantope 1024 1) := ⟨⟨topKDiag 1024 1, hE00_fan⟩⟩
    refine le_antisymm (ciSup_le fun M ↦ diag_le_one_of_mem_fantope M.2 0) ?_
    have htop00 : (topKDiag 1024 1) 0 0 = 1 := by simp [topKDiag_def]
    exact htop00 ▸ le_ciSup hbdd_M00 ⟨topKDiag 1024 1, hE00_fan⟩
  have hgap1 : (⨆ M : fantope 1024 1, worstCaseExplainedVar SigmaHat M.1) -
      worstCaseExplainedVar SigmaHat Mhat = 1 - Mhat 0 0 := by
    simp_rw [hwc_eq]
    rw [hsup_eq]
  have hωhat_simp : ωhat ∈ probSimplex 2 :=
    posProbSimplex_subset_probSimplex 2
      (stablePcaAvgOmega_mem_posProbSimplex (by decide) (by decide) SigmaHat 1 ηM_lit ηω_lit)
  have hgap7 : (⨆ M : fantope 1024 1, traceInner (weightedCov SigmaHat ωhat) M.1) -
      (⨅ ω : probSimplex 2, traceInner (weightedCov SigmaHat ω.1) Mhat) = 1 - Mhat 0 0 := by
    have hw_hat : weightedCov SigmaHat ωhat = rankOneCoord0 1024 := by
      rw [hS_eq]
      exact weightedCov_const_of_mem_probSimplex _ hωhat_simp
    have htr_eq : ∀ M : Matrix (Fin 1024) (Fin 1024) ℝ,
        traceInner (rankOneCoord0 1024) M = M 0 0 := fun M ↦ by
      rw [rankOneCoord0, traceInner_diagonal_single_left, one_mul]
    have hinf_const : (fun ω : probSimplex 2 ↦ traceInner (weightedCov SigmaHat ω.1) Mhat) =
        fun _ ↦ Mhat 0 0 := by
      ext ω
      rw [hS_eq, weightedCov_const_of_mem_probSimplex _ ω.2, htr_eq]
    have : Nonempty (probSimplex 2) := ⟨⟨ωhat, hωhat_simp⟩⟩
    rw [hw_hat]
    simp_rw [htr_eq]
    rw [hsup_eq, hinf_const, ciInf_const]
  have hε_lt : ε_claimed < 1 / 2 := by
    have hε_eq : ε_claimed = 8 * Real.sqrt 10 * Real.log 2 / 43 := by
      dsimp [ε_claimed]
      rw [hρ, mul_one, mul_one, one_mul, hlog1024,
        show 10 * Real.log (2 : ℝ) * Real.log (2 : ℝ) = 10 * (Real.log 2) ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq hlog2_pos.le]
      ring
    rw [hε_eq]
    nlinarith [hsqrt10_lt, hlog2_lt]
  refine ⟨hpsd, hρ, ?_, ?_⟩
  · rw [hgap1]; linarith
  · rw [hgap7]; linarith

/-! ### 2. Equality Condition in Symmetric von Neumann Trace Inequality -/

private def swap01Fin3 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 2

/-- **Counterexample to characterizing equality in the symmetric von Neumann trace bounds by
simultaneous diagonalizability alone**:
the $3 \times 3$ symmetric matrices $A = \mathrm{Diag}(2, 1, 0)$ and $B = \mathrm{Diag}(1, 2, 0)$
commute, are simultaneously diagonalized by the identity orthogonal matrix, and share the sorted
spectrum $\lambda = (2, 1, 0)$, yet satisfy strict inequalities
$\sum_{j=1}^3 \lambda_j \lambda_{4-j} < \mathrm{Tr}(AB) < \sum_{j=1}^3 \lambda_j^2$. -/
theorem erratum_vonNeumann_trace_eq_comm_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 0]
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 0]
    let lam : Fin 3 → ℝ := ![2, 1, 0]
    A.IsSymm ∧ B.IsSymm ∧ A * B = B * A ∧
      (∃ Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
        Qᵀ * A * Q = Matrix.diagonal ![2, 1, 0] ∧
        Qᵀ * B * Q = Matrix.diagonal ![1, 2, 0]) ∧
      Matrix.IsSortedEigenDecomp A lam 1 ∧
      (∃ V : Matrix (Fin 3) (Fin 3) ℝ, Matrix.IsSortedEigenDecomp B lam V) ∧
      (∑ j : Fin 3, lam j * lam (Fin.rev j)) < (A * B).trace ∧
      (A * B).trace < ∑ j : Fin 3, lam j * lam j := by
  intro A B lam
  have hanti : Antitone lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  let V : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if j = swap01Fin3 i then 1 else 0
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, swap01Fin3, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
  have heigA : Matrix.IsSortedEigenDecomp A lam 1 :=
    ⟨Submonoid.one_mem _, hanti, by simp [A, lam]⟩
  have heigB : Matrix.IsSortedEigenDecomp B lam V := by
    refine ⟨hV_orth, hanti, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, lam, V, swap01Fin3, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
  have hcomm : A * B = B * A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, mul_comm]
  have htr : (A * B).trace = 4 := by
    simp only [A, B, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
    norm_num
  have hlow : (∑ j : Fin 3, lam j * lam (Fin.rev j)) = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [lam, Fin.rev]
  have hhigh : (∑ j : Fin 3, lam j * lam j) = 5 := by
    rw [Fin.sum_univ_three]
    norm_num [lam]
  refine ⟨Matrix.isSymm_diagonal _, Matrix.isSymm_diagonal _, hcomm,
    ⟨1, Submonoid.one_mem _, by simp [A], by simp [B]⟩, heigA, ⟨V, heigB⟩, ?_, ?_⟩
  · rw [hlow, htr]; norm_num
  · rw [htr, hhigh]; norm_num

/-! ### 3. Converse Nondifferentiability Remark at Eigenvalue Collisions -/

/-- **Counterexample to nondifferentiability of $\phi(\omega)$ at eigenvalue collisions**:
at $L = 2, d = 3, k = 1$ with distinct positive-definite source matrices $\Sigma^{(1)} = I_3$ and
$\Sigma^{(2)} = 2 I_3$, every weight $\omega \in \Delta^2$ produces colliding top eigenvalues
$\lambda_1(\Sigma(\omega)) = \lambda_2(\Sigma(\omega))$ across $k = 1$ and multiple distinct
Fantope maximizers in $\mathcal{F}^1$, yet $\phi(\omega) = \omega_1 + 2\omega_2$ is Fréchet
differentiable everywhere on $\mathbb{R}^2$ with singleton convex subdifferential $\{(1, 2)\}$. -/
theorem erratum_eigenvalue_collision_differentiable_counterexample :
    let Sigma : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![1, (2 : ℝ) • 1]
    Sigma 0 ≠ Sigma 1 ∧
      (∀ l : Fin 2, (Sigma l).PosDef) ∧
      (∀ ω ∈ probSimplex 2,
        Matrix.IsSortedEigenDecomp (weightedCov Sigma ω)
            (fun _ : Fin 3 ↦ ω 0 + 2 * ω 1) 1 ∧
          (∃ M₁ ∈ fantope 3 1, ∃ M₂ ∈ fantope 3 1, M₁ ≠ M₂ ∧
            traceInner (weightedCov Sigma ω) M₁ = dualEigenSum Sigma 1 ω ∧
            traceInner (weightedCov Sigma ω) M₂ = dualEigenSum Sigma 1 ω)) ∧
      dualEigenSum Sigma 1 = (fun ω : Fin 2 → ℝ ↦ ω 0 + 2 * ω 1) ∧
      Differentiable ℝ (dualEigenSum Sigma 1) ∧
      (∀ ω : Fin 2 → ℝ,
        HasFDerivAt (dualEigenSum Sigma 1) (dualEigenSumGrad Sigma 1 1) ω ∧
          {g : Fin 2 → ℝ | ∀ ω' : Fin 2 → ℝ,
            dualEigenSum Sigma 1 ω + ∑ l : Fin 2, g l * (ω' l - ω l) ≤
              dualEigenSum Sigma 1 ω'} = {![1, 2]}) := by
  intro Sigma
  have hne01 : Sigma 0 ≠ Sigma 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
    norm_num [Sigma] at h00
  have hpd : ∀ l : Fin 2, (Sigma l).PosDef := fun l ↦ by
    fin_cases l
    · exact Matrix.PosDef.one
    · exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hwcov : ∀ ω : Fin 2 → ℝ,
      weightedCov Sigma ω = (ω 0 + 2 * ω 1) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := fun ω ↦ by
    ext i j
    simp [Fin.sum_univ_two, Sigma]
    ring
  have htr_id : ∀ M ∈ fantope 3 1, traceInner (1 : Matrix (Fin 3) (Fin 3) ℝ) M = 1 :=
    fun M hM ↦ by
      rw [traceInner_eq_trace_transpose_mul, Matrix.transpose_one, Matrix.one_mul,
        trace_of_mem_fantope hM, Nat.cast_one]
  have hφ_eq : dualEigenSum Sigma 1 = fun ω : Fin 2 → ℝ ↦ ω 0 + 2 * ω 1 := by
    ext ω
    rw [dualEigenSum_def]
    obtain ⟨M₀, hM₀⟩ := (fantope_nonempty_iff 3 1).mpr (by decide)
    have himg : ((fun M ↦ traceInner (weightedCov Sigma ω) M) '' fantope 3 1) =
        {ω 0 + 2 * ω 1} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨M, hM, rfl⟩
        rw [hwcov ω, traceInner_smul_left, htr_id M hM, mul_one]
      · rintro rfl
        exact ⟨M₀, hM₀, by rw [hwcov ω, traceInner_smul_left, htr_id M₀ hM₀, mul_one]⟩
    rw [himg, csSup_singleton]
  have hM1_fan : topKDiag 3 1 ∈ fantope 3 1 := topKDiag_mem_fantope (by decide)
  let U12 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if j = swap01Fin3 i then 1 else 0
  have hU12 : U12 ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U12, swap01Fin3, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
  have hM2_fan : topKProjector 1 U12 ∈ fantope 3 1 :=
    rankKProjectors_subset_fantope 3 1 (topKProjector_mem_rankKProjectors (by decide : 1 ≤ 3) hU12)
  have hM12_ne : topKDiag 3 1 ≠ topKProjector 1 U12 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
    simp [topKDiag_def, topKProjector_def, U12, swap01Fin3, Matrix.mul_apply,
      Fin.sum_univ_three, Function.swap] at h00
  have hfderiv : ∀ ω : Fin 2 → ℝ,
      HasFDerivAt (dualEigenSum Sigma 1) (dualEigenSumGrad Sigma 1 1) ω := fun ω ↦ by
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    have hlin_grad : dualEigenSumGrad Sigma 1 1 = p0 + (2 : ℝ) • p1 := by
      ext h
      have htop_fan : topKProjector 1 (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ fantope 3 1 := by
        simpa [topKProjector_def] using hM1_fan
      rw [dualEigenSumGrad_apply, Fin.sum_univ_two]
      simp only [p0, p1, Sigma, Matrix.cons_val_zero, Matrix.cons_val_one,
        traceInner_smul_left, htr_id _ htop_fan, mul_one, add_apply,
        smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    rw [hφ_eq, hlin_grad]
    exact p0.hasFDerivAt.add (p1.hasFDerivAt.const_smul (2 : ℝ))
  refine ⟨hne01, hpd, ?_, hφ_eq, fun ω ↦ (hfderiv ω).differentiableAt, fun ω ↦ ⟨hfderiv ω, ?_⟩⟩
  · intro ω _
    have heig : Matrix.IsSortedEigenDecomp (weightedCov Sigma ω)
        (fun _ : Fin 3 ↦ ω 0 + 2 * ω 1) 1 := by
      refine ⟨Submonoid.one_mem _, antitone_const, ?_⟩
      rw [hwcov ω, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    refine ⟨heig, topKDiag 3 1, hM1_fan, topKProjector 1 U12, hM2_fan, hM12_ne, ?_, ?_⟩
    · rw [hφ_eq, hwcov ω, traceInner_smul_left, htr_id _ hM1_fan, mul_one]
    · rw [hφ_eq, hwcov ω, traceInner_smul_left, htr_id _ hM2_fan, mul_one]
  · ext g
    rw [Set.mem_ofPred, Set.mem_singleton_iff]
    constructor
    · intro hg
      have h0p := hg (ω + Pi.single 0 1)
      have h0m := hg (ω - Pi.single 0 1)
      have h1p := hg (ω + Pi.single 1 1)
      have h1m := hg (ω - Pi.single 1 1)
      rw [hφ_eq] at h0p h0m h1p h1m
      simp [Fin.sum_univ_two] at h0p h0m h1p h1m
      ext l
      fin_cases l <;> dsimp <;> linarith
    · rintro rfl ω'
      rw [hφ_eq, Fin.sum_univ_two]
      dsimp
      linarith

end Papers.arxiv_2505_00940
