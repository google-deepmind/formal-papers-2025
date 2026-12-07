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

public import Papers.arxiv_2505_00940.BregmanMirrorProx
public import Papers.arxiv_2505_00940.FantopeMirrorUpdate
public import Papers.arxiv_2505_00940.OperatorNorms
public import Papers.arxiv_2505_00940.SimplexEntropy

/-!
# Mirror-Prox Algorithm for StablePCA, Projection Step, Certificate, and Convergence

Formalizes Algorithm 1, closed-form Mirror-Prox iterates, Frobenius rank-`k` projection,
certificate bound, simplex entropy range (Lemma 8), Theorem 7, and repaired Theorem 1 of Wang,
Liu, Lei, Bach, and Guo (`arXiv:2505.00940v3`):

1. **Rank-`k` Frobenius projection**: `symmTopKProjector` and Frobenius optimality over
   `rankKProjectors d k`.
2. **Algorithm 1 and closed-form updates**: `stablePcaMidpoint`, `stablePcaNextStep`,
   `stablePcaZSeq`, `stablePcaWSeq`, `stablePcaAvgM`, `stablePcaAvgOmega`, `stablePcaProjM`,
   `stablePcaCert`, closed-form formulas, and Fantope/PosDef/simplex invariants.
3. **Certificate bound**: `projCertificate_upper_bound` and
   `stablePca_projCertificate_upper_bound`.
4. **Simplex entropy range and Mirror-Prox convergence (Lemma 8, Theorem 7, Theorem 1)**:
   `simplexNegEntropy_probSimplex_sSup_eq_zero`, `simplexNegEntropy_probSimplex_sInf_eq_neg_log`,
   `simplexNegEntropy_probSimplex_range_eq`, `stablePcaStepEta`, `stablePcaStepM`,
   `stablePcaStepOmega`, `stablePca_mirrorProx_general`, `stablePca_mirrorProx_saddle_gap`
   (Theorem 7), and `stablePca_mirrorProx_opt_gap` (Theorem 1).

## Main declarations

- `Papers.arxiv_2505_00940.symmTopKProjector`,
  `Papers.arxiv_2505_00940.symmTopKProjector_frobeniusNorm_le`: deterministic top-`k`
  eigenprojector and Frobenius optimality on `rankKProjectors d k`.
- `Papers.arxiv_2505_00940.stablePcaZSeq`, `Papers.arxiv_2505_00940.stablePcaWSeq`,
  `Papers.arxiv_2505_00940.stablePcaAvgM`, `Papers.arxiv_2505_00940.stablePcaAvgOmega`,
  `Papers.arxiv_2505_00940.stablePcaProjM`, `Papers.arxiv_2505_00940.stablePcaCert`:
  Algorithm 1 iterates, ergodic averages, rank-`k` output, and projection certificate.
- `Papers.arxiv_2505_00940.simplexNegEntropy_probSimplex_sSup_eq_zero`,
  `Papers.arxiv_2505_00940.simplexNegEntropy_probSimplex_sInf_eq_neg_log`,
  `Papers.arxiv_2505_00940.simplexNegEntropy_probSimplex_range_eq`: exact simplex negative
  entropy supremum, infimum, and $\log L$ range identity on `probSimplex L`.
- `Papers.arxiv_2505_00940.stablePca_mirrorProx_saddle_gap`,
  `Papers.arxiv_2505_00940.stablePca_mirrorProx_opt_gap`,
  `Papers.arxiv_2505_00940.stablePcaProjM_opt_gap_le`: Theorem 7, repaired Theorem 1, and joint
  projected output guarantee.

## Source correspondence

- `main.tex`:
  - Section 3.2 (Algorithm 1, closed-form updates, averaged iterates, rank-`k` projection, and
    certificate $\tau$), Section 4.1 (Theorem 1), Appendices B.2, B.8, and C.6 (Theorem 7 and
    Lemma 8): all declarations in this module.

## Formalization notes

In `arXiv:2505.00940v3` (Theorem 1 and proof of Theorem 7), the displayed formula for $\eta$ (and
$\eta_M, \eta_\omega$) places $\log(d/k)$ in the denominator instead of the numerator.
`stablePcaStepEta` uses $\eta = \frac{\sqrt{k \log(d/k) \log L}}{4 k \rho_{\max}}$ matching
$\frac{\sqrt{ab}}{4 k \beta}$ with $a = \log L$ and $b = k \log(d/k)$.
-/

public section

namespace Papers.arxiv_2505_00940

open Finset Real Set
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Rank-`k` Frobenius Projection (`\label{eq: proj}`) -/

section RankKFrobeniusProjection

/-- Deterministic top-`k` orthogonal eigenprojector of a symmetric (Hermitian) matrix `M`,
computing $\arg\min_{P \in \mathcal{P}^k} \|P - M\|_F$ (`\label{eq: proj}`); `0` if not Hermitian.
-/
@[expose] noncomputable def symmTopKProjector {d : ℕ} (k : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  if hM : M.IsHermitian then
    topKProjector k (Classical.choose (Classical.choose_spec hM.exists_isSortedEigenDecomp))
  else 0

/-- Definitional equation for `symmTopKProjector`. -/
theorem symmTopKProjector_def {d : ℕ} (k : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    symmTopKProjector k M =
      if hM : M.IsHermitian then
        topKProjector k (Classical.choose (Classical.choose_spec hM.exists_isSortedEigenDecomp))
      else 0 := rfl

/-- For Hermitian `M`, `symmTopKProjector k M = topKProjector k U` for a sorted orthogonal
eigendecomposition `(lam, U)` of `M`. -/
theorem exists_isSortedEigenDecomp_symmTopKProjector {d : ℕ} (k : ℕ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    ∃ lam U, Matrix.IsSortedEigenDecomp M lam U ∧ symmTopKProjector k M = topKProjector k U := by
  refine ⟨Classical.choose hM.exists_isSortedEigenDecomp,
    Classical.choose (Classical.choose_spec hM.exists_isSortedEigenDecomp),
    Classical.choose_spec (Classical.choose_spec hM.exists_isSortedEigenDecomp), ?_⟩
  simp only [symmTopKProjector_def, hM, ↓reduceDIte]

/-- For `k ≤ d` and Hermitian `M`, `symmTopKProjector k M ∈ rankKProjectors d k`. -/
theorem symmTopKProjector_mem_rankKProjectors {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hk : k ≤ d) (hM : M.IsHermitian) : symmTopKProjector k M ∈ rankKProjectors d k := by
  obtain ⟨_, U, heig, hproj⟩ := exists_isSortedEigenDecomp_symmTopKProjector k hM
  rw [hproj]
  exact topKProjector_mem_rankKProjectors hk (Matrix.isSortedEigenDecomp_iff.mp heig).1

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius distance identity for `P ∈ rankKProjectors d k`:
$\|P - M\|_F^2 = k + \|M\|_F^2 - 2\langle M, P\rangle$. -/
theorem frobeniusNormSq_sub_eq_of_mem_rankKProjectors {d k : ℕ}
    {M P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) :
    ‖P - M‖ ^ 2 = (k : ℝ) + ‖M‖ ^ 2 - 2 * traceInner M P := by
  rw [← real_inner_self_eq_norm_sq, ← traceInner_def (P - M) (P - M),
    traceInner_sub_left, traceInner_sub_right, traceInner_sub_right,
    traceInner_def P P, traceInner_def M M, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    frobenius_norm_sq_of_mem_rankKProjectors hP, traceInner_comm P M]
  ring

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius optimality of `symmTopKProjector` (`\label{eq: proj}`)**: for `k ≤ d` and
Hermitian `M`, `symmTopKProjector k M` minimizes `‖P - M‖ ^ 2` over `rankKProjectors d k`. -/
theorem symmTopKProjector_frobeniusNormSq_le {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hk : k ≤ d) (hM : M.IsHermitian) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ rankKProjectors d k) :
    ‖symmTopKProjector k M - M‖ ^ 2 ≤ ‖P - M‖ ^ 2 := by
  obtain ⟨lam, U, heig, hproj⟩ := exists_isSortedEigenDecomp_symmTopKProjector k hM
  rw [frobeniusNormSq_sub_eq_of_mem_rankKProjectors (symmTopKProjector_mem_rankKProjectors hk hM),
    frobeniusNormSq_sub_eq_of_mem_rankKProjectors hP]
  have hle := traceInner_le_sum_top_eigenvalues_of_mem_fantope heig
    (rankKProjectors_subset_fantope d k hP) hk
  have heq : traceInner M (symmTopKProjector k M) = ∑ i : Fin k, lam (Fin.castLE hk i) := by
    rw [hproj]; exact traceInner_topKProjector_eq_sum_top_eigenvalues heig hk
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius norm optimality of `symmTopKProjector` (`\label{eq: proj}`)**: for `k ≤ d` and
Hermitian `M`, `symmTopKProjector k M` minimizes `‖P - M‖` over `rankKProjectors d k`. -/
theorem symmTopKProjector_frobeniusNorm_le {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hk : k ≤ d) (hM : M.IsHermitian) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ rankKProjectors d k) :
    ‖symmTopKProjector k M - M‖ ≤ ‖P - M‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (symmTopKProjector k M - M)),
    ← Real.sqrt_sq (norm_nonneg (P - M))]
  exact Real.sqrt_le_sqrt (symmTopKProjector_frobeniusNormSq_le hk hM hP)

end RankKFrobeniusProjection

/-! ### 2. Algorithm 1 Iterates (`\label{algo: mp}`), Closed Forms, and Invariants -/

section AlgorithmOneIterates

/-- Midpoint Mirror-Prox step $(M^{t+1/2}, \omega^{t+1/2})$ from `z`
(`\label{eq: mirror middle update}`, `\label{eq: omega update 1}`). -/
@[expose] noncomputable def stablePcaMidpoint {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (z : Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ)) :
    Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ) :=
  (fantopeMirrorUpdate k z.1 (ηM • stablePcaGradM Sigma z.1 z.2),
    simplexMirrorUpdate z.2 (fun l ↦ ηω * stablePcaGradOmega Sigma z.1 z.2 l))

/-- Definitional equation for `stablePcaMidpoint`. -/
theorem stablePcaMidpoint_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (z : Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ)) :
    stablePcaMidpoint Sigma k ηM ηω z =
      (fantopeMirrorUpdate k z.1 (ηM • stablePcaGradM Sigma z.1 z.2),
        simplexMirrorUpdate z.2 (fun l ↦ ηω * stablePcaGradOmega Sigma z.1 z.2 l)) := rfl

/-- Extragradient Mirror-Prox step $(M^{t+1}, \omega^{t+1})$ from `z` using midpoint `w`
(`\label{eq: mirror final update}`, `\label{eq: omega update 2}`). -/
@[expose] noncomputable def stablePcaNextStep {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (z w : Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ)) :
    Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ) :=
  (fantopeMirrorUpdate k z.1 (ηM • stablePcaGradM Sigma w.1 w.2),
    simplexMirrorUpdate z.2 (fun l ↦ ηω * stablePcaGradOmega Sigma w.1 w.2 l))

/-- Definitional equation for `stablePcaNextStep`. -/
theorem stablePcaNextStep_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (z w : Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ)) :
    stablePcaNextStep Sigma k ηM ηω z w =
      (fantopeMirrorUpdate k z.1 (ηM • stablePcaGradM Sigma w.1 w.2),
        simplexMirrorUpdate z.2 (fun l ↦ ηω * stablePcaGradOmega Sigma w.1 w.2 l)) := rfl

/-- Main iterate sequence $z^t = (M^t, \omega^t)$ of Algorithm 1 (`\label{algo: mp}`), initialized
at $(\frac{k}{d} I_d, \frac{1}{L}\mathbf{1}_L)$. -/
@[expose] noncomputable def stablePcaZSeq {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ)
  | 0 => (initFantopeMatrix d k, uniformWeights L)
  | t + 1 =>
    let zt := stablePcaZSeq Sigma k ηM ηω t
    stablePcaNextStep Sigma k ηM ηω zt (stablePcaMidpoint Sigma k ηM ηω zt)

@[simp, grind =]
theorem stablePcaZSeq_zero {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) :
    stablePcaZSeq Sigma k ηM ηω 0 = (initFantopeMatrix d k, uniformWeights L) := rfl

@[simp, grind =]
theorem stablePcaZSeq_succ {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (t : ℕ) :
    stablePcaZSeq Sigma k ηM ηω (t + 1) =
      stablePcaNextStep Sigma k ηM ηω (stablePcaZSeq Sigma k ηM ηω t)
        (stablePcaMidpoint Sigma k ηM ηω (stablePcaZSeq Sigma k ηM ηω t)) := rfl

/-- Midpoint iterate sequence $w^t = (M^{t+1/2}, \omega^{t+1/2})$ of Algorithm 1
(`\label{algo: mp}`). -/
@[expose] noncomputable def stablePcaWSeq {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (t : ℕ) : Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ) :=
  stablePcaMidpoint Sigma k ηM ηω (stablePcaZSeq Sigma k ηM ηω t)

/-- Definitional equation for `stablePcaWSeq`. -/
theorem stablePcaWSeq_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (t : ℕ) :
    stablePcaWSeq Sigma k ηM ηω t =
      stablePcaMidpoint Sigma k ηM ηω (stablePcaZSeq Sigma k ηM ηω t) := rfl

/-- Averaged primal iterate $\widehat{M}_T = \frac{1}{T}\sum_{t=0}^{T-1} M^{t+1/2}$
(`\label{eq: averaged iterates}`). -/
@[expose] noncomputable def stablePcaAvgM {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (T : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, (stablePcaWSeq Sigma k ηM ηω t).1

/-- Definitional equation for `stablePcaAvgM`. -/
theorem stablePcaAvgM_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (T : ℕ) :
    stablePcaAvgM Sigma k ηM ηω T =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, (stablePcaWSeq Sigma k ηM ηω t).1 := rfl

/-- Averaged dual weights $\widehat{\omega}_T = \frac{1}{T}\sum_{t=0}^{T-1} \omega^{t+1/2}$
(`\label{eq: averaged iterates}`). -/
@[expose] noncomputable def stablePcaAvgOmega {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (T : ℕ) : Fin L → ℝ :=
  fun l ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (stablePcaWSeq Sigma k ηM ηω t).2 l

/-- Definitional equation for `stablePcaAvgOmega`. -/
theorem stablePcaAvgOmega_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (T : ℕ) :
    stablePcaAvgOmega Sigma k ηM ηω T =
      fun l ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (stablePcaWSeq Sigma k ηM ηω t).2 l := rfl

@[simp, grind =]
theorem stablePcaAvgOmega_apply {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (T : ℕ) (l : Fin L) :
    stablePcaAvgOmega Sigma k ηM ηω T l =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (stablePcaWSeq Sigma k ηM ηω t).2 l := rfl

/-- Projected rank-`k` output $\widehat{P}_T$ of Algorithm 1 (`\label{eq: proj}`,
`\label{algo: mp}`). -/
@[expose] noncomputable def stablePcaProjM {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (T : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  symmTopKProjector k (stablePcaAvgM Sigma k ηM ηω T)

/-- Definitional equation for `stablePcaProjM`. -/
theorem stablePcaProjM_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (T : ℕ) :
    stablePcaProjM Sigma k ηM ηω T = symmTopKProjector k (stablePcaAvgM Sigma k ηM ηω T) := rfl

/-- Projection certificate $\tau$ returned by Algorithm 1 (`\label{eq: certificate}`,
`\label{algo: mp}`). -/
@[expose] noncomputable def stablePcaCert {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (T : ℕ) : ℝ :=
  projCertificate Sigma (stablePcaAvgM Sigma k ηM ηω T) (stablePcaProjM Sigma k ηM ηω T)

/-- Definitional equation for `stablePcaCert`. -/
theorem stablePcaCert_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (T : ℕ) :
    stablePcaCert Sigma k ηM ηω T =
      projCertificate Sigma (stablePcaAvgM Sigma k ηM ηω T) (stablePcaProjM Sigma k ηM ηω T) := rfl

/-- Gradient sign identity for primal update (`\label{eq: omega update 1}`,
`\label{eq: omega update 2}`): $\eta_M \nabla_M f(M, \omega) = -\eta_M \Sigma(\omega)$. -/
theorem smul_stablePcaGradM_eq {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ) (ηM : ℝ) :
    ηM • stablePcaGradM Sigma M ω = -(ηM • weightedCov Sigma ω) := by
  rw [stablePcaGradM_def, smul_neg]

/-- Gradient sign identity for dual update (`\label{eq: omega update 1}`,
`\label{eq: omega update 2}`): $\eta_\omega (\nabla_\omega f(M, \omega))_l =
-\eta_\omega \langle \Sigma^{(l)}, M \rangle$. -/
theorem mul_stablePcaGradOmega_eq {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ) (ηω : ℝ) (l : Fin L) :
    ηω * stablePcaGradOmega Sigma M ω l = -ηω * traceInner (Sigma l) M := by
  rw [stablePcaGradOmega_apply]; ring

/-- Closed-form matrix update for `stablePcaMidpoint` (`\label{eq: omega update 1}`). -/
theorem stablePcaMidpoint_fst {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (z : Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ)) :
    (stablePcaMidpoint Sigma k ηM ηω z).1 =
      fantopeMirrorFromDual k (cfc Real.log z.1 + ηM • weightedCov Sigma z.2) := by
  rw [stablePcaMidpoint_def, fantopeMirrorUpdate_def, smul_stablePcaGradM_eq, sub_neg_eq_add]

/-- Closed-form simplex update for `stablePcaMidpoint` (`\label{eq: omega update 1}`). -/
theorem stablePcaMidpoint_snd {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (z : Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ)) (l : Fin L) :
    (stablePcaMidpoint Sigma k ηM ηω z).2 l =
      (z.2 l * Real.exp (-ηω * traceInner (Sigma l) z.1)) /
        ∑ r : Fin L, z.2 r * Real.exp (-ηω * traceInner (Sigma r) z.1) := by
  simp only [stablePcaMidpoint_def, simplexMirrorUpdate_apply, mul_stablePcaGradOmega_eq]

/-- Closed-form matrix update for `stablePcaNextStep` (`\label{eq: omega update 2}`). -/
theorem stablePcaNextStep_fst {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (z w : Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ)) :
    (stablePcaNextStep Sigma k ηM ηω z w).1 =
      fantopeMirrorFromDual k (cfc Real.log z.1 + ηM • weightedCov Sigma w.2) := by
  rw [stablePcaNextStep_def, fantopeMirrorUpdate_def, smul_stablePcaGradM_eq, sub_neg_eq_add]

/-- Closed-form simplex update for `stablePcaNextStep` (`\label{eq: omega update 2}`). -/
theorem stablePcaNextStep_snd {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (z w : Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ)) (l : Fin L) :
    (stablePcaNextStep Sigma k ηM ηω z w).2 l =
      (z.2 l * Real.exp (-ηω * traceInner (Sigma l) w.1)) /
        ∑ r : Fin L, z.2 r * Real.exp (-ηω * traceInner (Sigma r) w.1) := by
  simp only [stablePcaNextStep_def, simplexMirrorUpdate_apply, mul_stablePcaGradOmega_eq]

/-- Closed-form midpoint matrix update $M^{t+1/2}$ (`\label{eq: omega update 1}`). -/
theorem stablePcaWSeq_fst_eq {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (t : ℕ) :
    (stablePcaWSeq Sigma k ηM ηω t).1 = fantopeMirrorFromDual k
      (cfc Real.log (stablePcaZSeq Sigma k ηM ηω t).1 +
        ηM • weightedCov Sigma (stablePcaZSeq Sigma k ηM ηω t).2) :=
  stablePcaMidpoint_fst Sigma k ηM ηω _

/-- Closed-form midpoint simplex update $\omega^{t+1/2}$ (`\label{eq: omega update 1}`). -/
theorem stablePcaWSeq_snd_eq {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (t : ℕ) (l : Fin L) :
    (stablePcaWSeq Sigma k ηM ηω t).2 l =
      ((stablePcaZSeq Sigma k ηM ηω t).2 l *
          Real.exp (-ηω * traceInner (Sigma l) (stablePcaZSeq Sigma k ηM ηω t).1)) /
        ∑ r : Fin L, (stablePcaZSeq Sigma k ηM ηω t).2 r *
          Real.exp (-ηω * traceInner (Sigma r) (stablePcaZSeq Sigma k ηM ηω t).1) :=
  stablePcaMidpoint_snd Sigma k ηM ηω _ l

/-- Closed-form extragradient matrix update $M^{t+1}$ (`\label{eq: omega update 2}`). -/
theorem stablePcaZSeq_succ_fst_eq {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (t : ℕ) :
    (stablePcaZSeq Sigma k ηM ηω (t + 1)).1 = fantopeMirrorFromDual k
      (cfc Real.log (stablePcaZSeq Sigma k ηM ηω t).1 +
        ηM • weightedCov Sigma (stablePcaWSeq Sigma k ηM ηω t).2) :=
  stablePcaNextStep_fst Sigma k ηM ηω _ _

/-- Closed-form extragradient simplex update $\omega^{t+1}$ (`\label{eq: omega update 2}`). -/
theorem stablePcaZSeq_succ_snd_eq {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (t : ℕ) (l : Fin L) :
    (stablePcaZSeq Sigma k ηM ηω (t + 1)).2 l =
      ((stablePcaZSeq Sigma k ηM ηω t).2 l *
          Real.exp (-ηω * traceInner (Sigma l) (stablePcaWSeq Sigma k ηM ηω t).1)) /
        ∑ r : Fin L, (stablePcaZSeq Sigma k ηM ηω t).2 r *
          Real.exp (-ηω * traceInner (Sigma r) (stablePcaWSeq Sigma k ηM ηω t).1) :=
  stablePcaNextStep_snd Sigma k ηM ηω _ _ l

private lemma isSymm_smul_stablePcaGradM {L d : ℕ}
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} (hSigma : ∀ l : Fin L, (Sigma l).IsSymm)
    (ηM : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ) :
    (ηM • stablePcaGradM Sigma M ω).IsSymm := by
  rw [smul_stablePcaGradM_eq]; exact ((isSymm_weightedCov hSigma ω).smul ηM).neg

/-- Feasibility and strict positive definiteness of `(stablePcaMidpoint Sigma k ηM ηω z).1`. -/
theorem stablePcaMidpoint_mem_fantope_and_posDef {L d k : ℕ} (hk0 : 0 < k) (hkd : k ≤ d)
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} (hSigma : ∀ l : Fin L, (Sigma l).IsSymm)
    (ηM ηω : ℝ) (z : Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ)) :
    (stablePcaMidpoint Sigma k ηM ηω z).1 ∈ fantope d k ∧
      (stablePcaMidpoint Sigma k ηM ηω z).1.PosDef :=
  fantopeMirrorUpdate_mem_fantope_and_posDef hk0 hkd z.1
    (isSymm_smul_stablePcaGradM hSigma ηM z.1 z.2)

/-- Feasibility and strict positive definiteness of `(stablePcaNextStep Sigma k ηM ηω z w).1`. -/
theorem stablePcaNextStep_mem_fantope_and_posDef {L d k : ℕ} (hk0 : 0 < k) (hkd : k ≤ d)
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} (hSigma : ∀ l : Fin L, (Sigma l).IsSymm)
    (ηM ηω : ℝ) (z w : Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ)) :
    (stablePcaNextStep Sigma k ηM ηω z w).1 ∈ fantope d k ∧
      (stablePcaNextStep Sigma k ηM ηω z w).1.PosDef :=
  fantopeMirrorUpdate_mem_fantope_and_posDef hk0 hkd z.1
    (isSymm_smul_stablePcaGradM hSigma ηM w.1 w.2)

/-- Strict simplex invariance for `stablePcaMidpoint`. -/
theorem stablePcaMidpoint_snd_mem_posProbSimplex {L d : ℕ} (hL : 0 < L)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (ηM ηω : ℝ)
    {z : Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ)} (hz : z.2 ∈ posProbSimplex L) :
    (stablePcaMidpoint Sigma k ηM ηω z).2 ∈ posProbSimplex L :=
  ⟨simplexMirrorUpdate_pos hL hz.1 _, simplexMirrorUpdate_sum_eq_one hL hz.1 _⟩

/-- Strict simplex invariance for `stablePcaNextStep`. -/
theorem stablePcaNextStep_snd_mem_posProbSimplex {L d : ℕ} (hL : 0 < L)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (ηM ηω : ℝ)
    {z w : Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ)} (hz : z.2 ∈ posProbSimplex L) :
    (stablePcaNextStep Sigma k ηM ηω z w).2 ∈ posProbSimplex L :=
  ⟨simplexMirrorUpdate_pos hL hz.1 _, simplexMirrorUpdate_sum_eq_one hL hz.1 _⟩

/-- For `0 < k ≤ d` and symmetric `Sigma`, `(stablePcaZSeq Sigma k ηM ηω t).1` lies in
`fantope d k` and is positive definite. -/
theorem stablePcaZSeq_fst_mem_fantope_and_posDef {L d k : ℕ} (hk0 : 0 < k) (hkd : k ≤ d)
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} (hSigma : ∀ l : Fin L, (Sigma l).IsSymm)
    (ηM ηω : ℝ) (t : ℕ) :
    (stablePcaZSeq Sigma k ηM ηω t).1 ∈ fantope d k ∧
      (stablePcaZSeq Sigma k ηM ηω t).1.PosDef := by
  cases t with
  | zero => exact ⟨initFantopeMatrix_mem_fantope (lt_of_lt_of_le hk0 hkd) hkd,
      initFantopeMatrix_posDef hk0 hkd⟩
  | succ t => exact stablePcaNextStep_mem_fantope_and_posDef hk0 hkd hSigma ηM ηω _ _

/-- For `0 < L`, `(stablePcaZSeq Sigma k ηM ηω t).2 ∈ posProbSimplex L`. -/
theorem stablePcaZSeq_snd_mem_posProbSimplex {L d : ℕ} (hL : 0 < L)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (ηM ηω : ℝ) (t : ℕ) :
    (stablePcaZSeq Sigma k ηM ηω t).2 ∈ posProbSimplex L := by
  induction t with
  | zero => exact uniformWeights_mem_posProbSimplex hL
  | succ t ih => exact stablePcaNextStep_snd_mem_posProbSimplex hL Sigma k ηM ηω ih

/-- For `0 < k ≤ d` and symmetric `Sigma`, `(stablePcaWSeq Sigma k ηM ηω t).1` lies in
`fantope d k` and is positive definite. -/
theorem stablePcaWSeq_fst_mem_fantope_and_posDef {L d k : ℕ} (hk0 : 0 < k) (hkd : k ≤ d)
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} (hSigma : ∀ l : Fin L, (Sigma l).IsSymm)
    (ηM ηω : ℝ) (t : ℕ) :
    (stablePcaWSeq Sigma k ηM ηω t).1 ∈ fantope d k ∧
      (stablePcaWSeq Sigma k ηM ηω t).1.PosDef :=
  stablePcaMidpoint_mem_fantope_and_posDef hk0 hkd hSigma ηM ηω _

/-- For `0 < L`, `(stablePcaWSeq Sigma k ηM ηω t).2 ∈ posProbSimplex L`. -/
theorem stablePcaWSeq_snd_mem_posProbSimplex {L d : ℕ} (hL : 0 < L)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (ηM ηω : ℝ) (t : ℕ) :
    (stablePcaWSeq Sigma k ηM ηω t).2 ∈ posProbSimplex L :=
  stablePcaMidpoint_snd_mem_posProbSimplex hL Sigma k ηM ηω
    (stablePcaZSeq_snd_mem_posProbSimplex hL Sigma k ηM ηω t)

/-- `stablePcaAvgM Sigma k ηM ηω T` is always Hermitian. -/
theorem stablePcaAvgM_isHermitian {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (T : ℕ) : (stablePcaAvgM Sigma k ηM ηω T).IsHermitian := by
  rw [stablePcaAvgM_def]
  refine (Finset.sum_induction _ (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.IsHermitian)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.isHermitian_zero fun t _ ↦ ?_).smul
    (IsSelfAdjoint.all ((T : ℝ)⁻¹))
  rw [stablePcaWSeq_def, stablePcaMidpoint_def]
  exact isHermitian_fantopeMirrorUpdate k _ _

/-- For `0 < k ≤ d`, `0 < T`, and symmetric `Sigma`, `stablePcaAvgM Sigma k ηM ηω T` lies in
`fantope d k` and is positive definite. -/
theorem stablePcaAvgM_mem_fantope_and_posDef {L d k T : ℕ} (hk0 : 0 < k) (hkd : k ≤ d)
    (hT : 0 < T) {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ}
    (hSigma : ∀ l : Fin L, (Sigma l).IsSymm) (ηM ηω : ℝ) :
    stablePcaAvgM Sigma k ηM ηω T ∈ fantope d k ∧ (stablePcaAvgM Sigma k ηM ηω T).PosDef := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hW := stablePcaWSeq_fst_mem_fantope_and_posDef hk0 hkd hSigma ηM ηω
  refine ⟨?_, ?_⟩
  · rw [stablePcaAvgM_def, Finset.smul_sum]
    refine (convex_fantope d k).sum_mem (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) ?_
      fun t _ ↦ (hW t).1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne']
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (stablePcaAvgM_isHermitian Sigma k ηM ηω T)
      fun x hx ↦ ?_
    rw [stablePcaAvgM_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
      dotProduct_sum]
    refine mul_pos (inv_pos.mpr hT_pos) ?_
    exact Finset.sum_pos' (fun t _ ↦ by simpa using (hW t).1.1.dotProduct_mulVec_nonneg x)
      ⟨0, Finset.mem_range.mpr hT, by simpa using (hW 0).2.dotProduct_mulVec_pos hx⟩

/-- For `0 < L` and `0 < T`, `stablePcaAvgOmega Sigma k ηM ηω T ∈ posProbSimplex L`. -/
theorem stablePcaAvgOmega_mem_posProbSimplex {L d T : ℕ} (hL : 0 < L) (hT : 0 < T)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (ηM ηω : ℝ) :
    stablePcaAvgOmega Sigma k ηM ηω T ∈ posProbSimplex L := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hW := stablePcaWSeq_snd_mem_posProbSimplex hL Sigma k ηM ηω
  refine ⟨fun l ↦ mul_pos (inv_pos.mpr hT_pos)
    (Finset.sum_pos (fun t _ ↦ (hW t).1 l) ⟨0, Finset.mem_range.mpr hT⟩), ?_⟩
  simp_rw [stablePcaAvgOmega_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun t _ ↦ (hW t).2, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hT_pos.ne']

/-- For `k ≤ d`, `stablePcaProjM Sigma k ηM ηω T ∈ rankKProjectors d k`. -/
theorem stablePcaProjM_mem_rankKProjectors {L d k : ℕ} (hk : k ≤ d)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (ηM ηω : ℝ) (T : ℕ) :
    stablePcaProjM Sigma k ηM ηω T ∈ rankKProjectors d k :=
  symmTopKProjector_mem_rankKProjectors hk (stablePcaAvgM_isHermitian Sigma k ηM ηω T)

end AlgorithmOneIterates

/-! ### 3. Certificate Upper Bound (`\label{eq: upper bound for P_T}`) -/

section CertificateBound

private lemma bddAbove_worstCaseExplainedVar_fantope {L d k : ℕ} (hL : 0 < L)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    BddAbove (Set.range fun M : fantope d k ↦ worstCaseExplainedVar Sigma M.1) := by
  refine ⟨Matrix.spectralNorm (Sigma ⟨0, hL⟩) * (k : ℝ), ?_⟩
  rintro _ ⟨M, rfl⟩
  exact (worstCaseExplainedVar_le Sigma M.1 ⟨0, hL⟩).trans
    ((le_abs_self _).trans (abs_traceInner_le_spectralNorm_mul_of_mem_fantope _ M.2))

private lemma bddAbove_worstCaseExplainedVar_rankKProjectors {L d k : ℕ} (hL : 0 < L)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    BddAbove (Set.range fun P : rankKProjectors d k ↦ worstCaseExplainedVar Sigma P.1) := by
  refine ⟨Matrix.spectralNorm (Sigma ⟨0, hL⟩) * (k : ℝ), ?_⟩
  rintro _ ⟨P, rfl⟩
  exact (worstCaseExplainedVar_le Sigma P.1 ⟨0, hL⟩).trans
    ((le_abs_self _).trans (abs_traceInner_le_spectralNorm_mul_of_mem_fantope _
      (rankKProjectors_subset_fantope d k P.2)))

/-- **Certificate upper bound (`\label{eq: upper bound for P_T}`)**: for `0 < L`, `k ≤ d`,
arbitrary `M`, and `P ∈ rankKProjectors d k`, the `rankKProjectors d k` optimality gap of `P` is
bounded above by the Fantope optimality gap of `M` plus `projCertificate Sigma M P`. -/
theorem projCertificate_upper_bound {L d k : ℕ} (hL : 0 < L) (hk : k ≤ d)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) :
    0 ≤ (⨆ Q : rankKProjectors d k, worstCaseExplainedVar Sigma Q.1) -
        worstCaseExplainedVar Sigma P ∧
      (⨆ Q : rankKProjectors d k, worstCaseExplainedVar Sigma Q.1) -
          worstCaseExplainedVar Sigma P ≤
        ((⨆ N : fantope d k, worstCaseExplainedVar Sigma N.1) -
            worstCaseExplainedVar Sigma M) + projCertificate Sigma M P := by
  obtain ⟨Q₀, hQ₀⟩ := (rankKProjectors_nonempty_iff d k).mpr hk
  have : Nonempty (rankKProjectors d k) := ⟨⟨Q₀, hQ₀⟩⟩
  have hlow := le_ciSup (bddAbove_worstCaseExplainedVar_rankKProjectors (k := k) hL Sigma) ⟨P, hP⟩
  have hsup_le : (⨆ Q : rankKProjectors d k, worstCaseExplainedVar Sigma Q.1) ≤
      ⨆ N : fantope d k, worstCaseExplainedVar Sigma N.1 :=
    ciSup_le fun Q ↦ le_ciSup (bddAbove_worstCaseExplainedVar_fantope (k := k) hL Sigma)
      ⟨Q.1, rankKProjectors_subset_fantope d k Q.2⟩
  rw [projCertificate_def]
  exact ⟨sub_nonneg.mpr hlow, by linarith⟩

/-- Certificate upper bound specialized to `stablePcaAvgM`, `stablePcaProjM`, and `stablePcaCert`
(`\label{eq: upper bound for P_T}`). -/
theorem stablePca_projCertificate_upper_bound {L d k : ℕ} (hL : 0 < L) (hk : k ≤ d)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (ηM ηω : ℝ) (T : ℕ) :
    0 ≤ (⨆ Q : rankKProjectors d k, worstCaseExplainedVar Sigma Q.1) -
        worstCaseExplainedVar Sigma (stablePcaProjM Sigma k ηM ηω T) ∧
      (⨆ Q : rankKProjectors d k, worstCaseExplainedVar Sigma Q.1) -
          worstCaseExplainedVar Sigma (stablePcaProjM Sigma k ηM ηω T) ≤
        ((⨆ N : fantope d k, worstCaseExplainedVar Sigma N.1) -
            worstCaseExplainedVar Sigma (stablePcaAvgM Sigma k ηM ηω T)) +
          stablePcaCert Sigma k ηM ηω T := by
  rw [stablePcaCert_def]
  exact projCertificate_upper_bound hL hk Sigma (stablePcaAvgM Sigma k ηM ηω T)
    (stablePcaProjM_mem_rankKProjectors hk Sigma ηM ηω T)

end CertificateBound

/-! ### 4. Step Sizes, Theorem 7 (`\label{thm: conv rates alg saddle}`), and Repaired Theorem 1 -/

section MirrorProxConvergenceRates

/-- Repaired joint step size $\eta = \frac{\sqrt{k \log(d/k) \log L}}{4 k \rho_{\max}}$. -/
@[expose] noncomputable def stablePcaStepEta {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) /
    (4 * (k : ℝ) * maxSourceOpNorm Sigma)

/-- Definitional equation for `stablePcaStepEta`. -/
theorem stablePcaStepEta_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    stablePcaStepEta Sigma k =
      Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) /
        (4 * (k : ℝ) * maxSourceOpNorm Sigma) := rfl

/-- Primal Fantope step size $\eta_M = \eta / \log L$ for Algorithm 1. -/
@[expose] noncomputable def stablePcaStepM {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) : ℝ :=
  stablePcaStepEta Sigma k / Real.log (L : ℝ)

/-- Definitional equation for `stablePcaStepM`. -/
theorem stablePcaStepM_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    stablePcaStepM Sigma k = stablePcaStepEta Sigma k / Real.log (L : ℝ) := rfl

/-- Dual simplex step size $\eta_\omega = \eta / (k \log(d/k))$ for Algorithm 1. -/
@[expose] noncomputable def stablePcaStepOmega {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) : ℝ :=
  stablePcaStepEta Sigma k / ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)))

/-- Definitional equation for `stablePcaStepOmega`. -/
theorem stablePcaStepOmega_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    stablePcaStepOmega Sigma k =
      stablePcaStepEta Sigma k / ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ))) := rfl

/-- Step-size stability check: for `1 < L`, `0 < k < d`, and `0 < maxSourceOpNorm Sigma`,
$\eta \cdot \beta = \frac{1}{2 k} \le \min\{\frac{1}{2 k}, 1\}$. -/
theorem stablePcaStepEta_mul_paperMirrorProxBeta_le {L d k : ℕ} (hL : 1 < L) (hk0 : 0 < k)
    (hkd : k < d) {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ}
    (hρ : 0 < maxSourceOpNorm Sigma) :
    stablePcaStepEta Sigma k * paperMirrorProxBeta (Real.log (L : ℝ))
      ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ))) 0
      (maxSourceOpNorm Sigma) (maxSourceOpNorm Sigma) 0 ≤ min (1 / (2 * (k : ℝ))) 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast hL)
  have hlogdk : 0 < Real.log ((d : ℝ) / (k : ℝ)) :=
    Real.log_pos ((one_lt_div hk_pos).mpr (by exact_mod_cast hkd))
  let c : ℝ := Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)
  have hc_pos : 0 < c := mul_pos hlogdk hlogL
  have harg : Real.log (L : ℝ) * ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ))) = (k : ℝ) * c := by
    dsimp [c]; ring
  have hsqrt_ab : Real.sqrt ((k : ℝ) * c) = Real.sqrt (k : ℝ) * Real.sqrt c :=
    Real.sqrt_mul hk_pos.le c
  have hbeta : paperMirrorProxBeta (Real.log (L : ℝ))
      ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ))) 0
      (maxSourceOpNorm Sigma) (maxSourceOpNorm Sigma) 0 =
      2 * maxSourceOpNorm Sigma / (Real.sqrt (k : ℝ) * Real.sqrt c) := by
    rw [paperMirrorProxBeta_def, harg, hsqrt_ab, zero_div, zero_div, max_self, max_self,
      max_eq_right (by positivity)]
    ring
  have heta : stablePcaStepEta Sigma k =
      Real.sqrt (k : ℝ) * Real.sqrt c / (4 * (k : ℝ) * maxSourceOpNorm Sigma) := by
    rw [stablePcaStepEta_def, show (k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ) =
      (k : ℝ) * c by dsimp [c]; ring, hsqrt_ab]
  have hprod : stablePcaStepEta Sigma k * paperMirrorProxBeta (Real.log (L : ℝ))
      ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ))) 0
      (maxSourceOpNorm Sigma) (maxSourceOpNorm Sigma) 0 = 1 / (2 * (k : ℝ)) := by
    rw [heta, hbeta]
    have hk_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    have hc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    field_simp [hρ.ne', hk_pos.ne', hk_ne, hc_ne]
    ring
  rw [hprod]
  refine le_min le_rfl ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
  rw [div_le_one (by positivity)]
  linarith

private lemma stablePca_mirrorStep_prox_le {L d k : ℕ} (hL : 0 < L) (hk0 : 0 < k) (hkd : k ≤ d)
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} (hSigma : ∀ l : Fin L, (Sigma l).IsSymm)
    {a b η : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z_prev w u : Matrix (Fin d) (Fin d) ℝ × (Fin L → ℝ)} (hz_prev : z_prev.2 ∈ posProbSimplex L)
    (hu : u ∈ ({M : Matrix (Fin d) (Fin d) ℝ | M ∈ fantope d k ∧ M.PosDef}) ×ˢ
      posProbSimplex L) :
    let next := (fantopeMirrorUpdate k z_prev.1 ((η / a) • stablePcaGradM Sigma w.1 w.2),
      simplexMirrorUpdate z_prev.2 (fun l ↦ (η / b) * stablePcaGradOmega Sigma w.1 w.2 l))
    η * jointPair traceInner (fun u v : Fin L → ℝ ↦ ∑ l : Fin L, u l * v l)
        (jointSaddleGrad (stablePcaGradM Sigma) (stablePcaGradOmega Sigma) w) (next - u) ≤
      jointBregmanDiv matrixKLDiv simplexKLDiv a b u z_prev -
        jointBregmanDiv matrixKLDiv simplexKLDiv a b u next -
        jointBregmanDiv matrixKLDiv simplexKLDiv a b next z_prev := by
  intro next
  have hmat := fantopeMirrorUpdate_bregman_prox_le hk0 hkd z_prev.1
    (isSymm_smul_stablePcaGradM hSigma (η / a) w.1 w.2) hu.1.1
  change traceInner ((η / a) • stablePcaGradM Sigma w.1 w.2) (next.1 - u.1) ≤
    matrixKLDiv u.1 z_prev.1 - matrixKLDiv u.1 next.1 - matrixKLDiv next.1 z_prev.1 at hmat
  rw [traceInner_smul_left] at hmat
  have hmat_a : η * traceInner (stablePcaGradM Sigma w.1 w.2) (next.1 - u.1) ≤
      a * matrixKLDiv u.1 z_prev.1 - a * matrixKLDiv u.1 next.1 -
        a * matrixKLDiv next.1 z_prev.1 := by
    have hmul := mul_le_mul_of_nonneg_left hmat ha.le
    have hlhs : a * ((η / a) * traceInner (stablePcaGradM Sigma w.1 w.2) (next.1 - u.1)) =
        η * traceInner (stablePcaGradM Sigma w.1 w.2) (next.1 - u.1) := by field_simp [ha.ne']
    linarith
  have hu2_c := mem_probSimplex_iff_coords.mp (posProbSimplex_subset_probSimplex L hu.2)
  let g : Fin L → ℝ := fun l ↦ (η / b) * stablePcaGradOmega Sigma w.1 w.2 l
  have hsimp := simplexMirrorUpdate_obj_sub_eq_klDiv hL hu2_c.1 hu2_c.2 hz_prev.1 g
  change (-(∑ l : Fin L, u.2 l * g l) + simplexKLDiv u.2 z_prev.2) -
      (-(∑ l : Fin L, next.2 l * g l) + simplexKLDiv next.2 z_prev.2) =
    simplexKLDiv u.2 next.2 at hsimp
  have hrew : (η / b) * ∑ l : Fin L, (-stablePcaGradOmega Sigma w.1 w.2 l) * (next.2 l - u.2 l) =
      (∑ l : Fin L, u.2 l * g l) - ∑ l : Fin L, next.2 l * g l := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by dsimp [g]; ring
  have hsimp_b : η * ∑ l : Fin L, (-stablePcaGradOmega Sigma w.1 w.2 l) * (next.2 l - u.2 l) =
      b * simplexKLDiv u.2 z_prev.2 - b * simplexKLDiv u.2 next.2 -
        b * simplexKLDiv next.2 z_prev.2 := by
    have hmul := congrArg (b * ·) (show (η / b) *
        ∑ l : Fin L, (-stablePcaGradOmega Sigma w.1 w.2 l) * (next.2 l - u.2 l) =
        simplexKLDiv u.2 z_prev.2 - simplexKLDiv u.2 next.2 -
          simplexKLDiv next.2 z_prev.2 by linarith)
    have hlhs : b * ((η / b) *
        ∑ l : Fin L, (-stablePcaGradOmega Sigma w.1 w.2 l) * (next.2 l - u.2 l)) =
        η * ∑ l : Fin L, (-stablePcaGradOmega Sigma w.1 w.2 l) * (next.2 l - u.2 l) := by
      field_simp [hb.ne']
    linarith
  rw [jointPair_def, jointSaddleGrad_fst, jointSaddleGrad_snd, Prod.fst_sub, Prod.snd_sub,
    jointBregmanDiv_def, jointBregmanDiv_def, jointBregmanDiv_def]
  change η * (traceInner (stablePcaGradM Sigma w.1 w.2) (next.1 - u.1) +
      ∑ l : Fin L, (-stablePcaGradOmega Sigma w.1 w.2) l * (next.2 - u.2) l) ≤ _
  simp only [Pi.neg_apply, Pi.sub_apply]
  linarith

private lemma stablePcaMinimaxObj_extend_boundary {L d k : ℕ} (hL : 0 < L) (hk0 : 0 < k)
    (hkd : k ≤ d) (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    {Mhat : Matrix (Fin d) (Fin d) ℝ} {ωhat : Fin L → ℝ} {ε : ℝ}
    (hint : ∀ M ∈ ({M : Matrix (Fin d) (Fin d) ℝ | M ∈ fantope d k ∧ M.PosDef}),
      ∀ ω ∈ posProbSimplex L,
        stablePcaMinimaxObj Sigma Mhat ω - stablePcaMinimaxObj Sigma M ωhat ≤ ε) :
    ∀ M ∈ fantope d k, ∀ ω ∈ probSimplex L,
      stablePcaMinimaxObj Sigma Mhat ω - stablePcaMinimaxObj Sigma M ωhat ≤ ε := by
  intro M hM ω hω
  let M₀ := initFantopeMatrix d k; let ω₀ := uniformWeights L
  have hM₀_fan := initFantopeMatrix_mem_fantope (lt_of_lt_of_le hk0 hkd) hkd
  have hM₀_pd := initFantopeMatrix_posDef hk0 hkd
  have hω₀_pos := uniformWeights_mem_posProbSimplex hL
  have hω_c := mem_probSimplex_iff_coords.mp hω
  have hcomb_le : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      (1 - δ) * (stablePcaMinimaxObj Sigma Mhat ω - stablePcaMinimaxObj Sigma M ωhat) +
        δ * (stablePcaMinimaxObj Sigma Mhat ω₀ - stablePcaMinimaxObj Sigma M₀ ωhat) ≤ ε := by
    intro δ hδ
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ.2
    let Mδ := (1 - δ) • M + δ • M₀; let ωδ : Fin L → ℝ := fun l ↦ (1 - δ) * ω l + δ * ω₀ l
    have hMδ_fan := convex_fantope d k hM hM₀_fan h1δ_pos.le hδ.1.le (by ring)
    have hMδ_pd : Mδ.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_mem_fantope hMδ_fan)
        fun x hx ↦ ?_
      change 0 < dotProduct (star x) (((1 - δ) • M + δ • M₀) *ᵥ x)
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, star_trivial]
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg h1δ_pos.le (by simpa using hM.1.dotProduct_mulVec_nonneg x))
        (mul_pos hδ.1 (by simpa using hM₀_pd.dotProduct_mulVec_pos hx))
    have hωδ_pos : ωδ ∈ posProbSimplex L := by
      refine ⟨fun l ↦ add_pos_of_nonneg_of_pos (mul_nonneg h1δ_pos.le (hω_c.1 l))
        (mul_pos hδ.1 (hω₀_pos.1 l)), ?_⟩
      dsimp only [ωδ, ω₀]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hω_c.2, hω₀_pos.2]; ring
    have hgap := hint Mδ ⟨hMδ_fan, hMδ_pd⟩ ωδ hωδ_pos
    have hlin_ω : stablePcaMinimaxObj Sigma Mhat ωδ =
        (1 - δ) * stablePcaMinimaxObj Sigma Mhat ω + δ * stablePcaMinimaxObj Sigma Mhat ω₀ := by
      simp only [stablePcaMinimaxObj_eq_neg_sum, ωδ]
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hlin_M : stablePcaMinimaxObj Sigma Mδ ωhat =
        (1 - δ) * stablePcaMinimaxObj Sigma M ωhat + δ * stablePcaMinimaxObj Sigma M₀ ωhat := by
      simp only [stablePcaMinimaxObj_def, Mδ, traceInner_add_right, traceInner_smul_right]; ring
    linarith
  set A := stablePcaMinimaxObj Sigma Mhat ω - stablePcaMinimaxObj Sigma M ωhat
  set B := stablePcaMinimaxObj Sigma Mhat ω₀ - stablePcaMinimaxObj Sigma M₀ ωhat
  by_contra hgt; push Not at hgt
  set d_gap := A - ε; set denom := |A - B| + 1; set δ := min (1 / 2 : ℝ) (d_gap / (2 * denom))
  have hd_pos : 0 < d_gap := sub_pos.mpr hgt
  have hden_pos : 0 < denom := by positivity
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hd_pos (by positivity))
  have hbound := hcomb_le δ ⟨hδ_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  have hδ_prod : δ * (A - B) < d_gap := by
    have h1 : δ * (A - B) ≤ δ * |A - B| := mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le
    have h2 : δ * |A - B| < δ * denom :=
      mul_lt_mul_of_pos_left (by dsimp [denom]; linarith) hδ_pos
    have h3 : δ * denom ≤ (d_gap / (2 * denom)) * denom :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hden_pos.le
    have h4 : (d_gap / (2 * denom)) * denom = d_gap / 2 := by field_simp [hden_pos.ne']
    linarith
  linarith [show (1 - δ) * A + δ * B = A - δ * (A - B) by ring]

private lemma bddAbove_traceInner_weightedCov_fantope {L d k : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ) :
    BddAbove (Set.range fun M : fantope d k ↦ traceInner (weightedCov Sigma ω) M.1) := by
  refine ⟨Matrix.spectralNorm (weightedCov Sigma ω) * (k : ℝ), ?_⟩
  rintro _ ⟨M, rfl⟩
  exact (le_abs_self _).trans (abs_traceInner_le_spectralNorm_mul_of_mem_fantope _ M.2)

private lemma saddle_gap_from_minimaxObj_gap {L d k : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) {Mhat : Matrix (Fin d) (Fin d) ℝ}
    {ωhat : Fin L → ℝ} {ε : ℝ} (hMhat : Mhat ∈ fantope d k) (hωhat : ωhat ∈ probSimplex L)
    (hgap : ∀ M ∈ fantope d k, ∀ ω ∈ probSimplex L,
      stablePcaMinimaxObj Sigma Mhat ω - stablePcaMinimaxObj Sigma M ωhat ≤ ε) :
    (⨆ M : fantope d k, traceInner (weightedCov Sigma ωhat) M.1) -
        (⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) Mhat) ≤ ε := by
  have : Nonempty (fantope d k) := ⟨⟨Mhat, hMhat⟩⟩
  have : Nonempty (probSimplex L) := ⟨⟨ωhat, hωhat⟩⟩
  have hinf_ge : (⨆ M : fantope d k, traceInner (weightedCov Sigma ωhat) M.1) - ε ≤
      ⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) Mhat := by
    refine le_ciInf fun ω ↦ sub_le_iff_le_add.mpr (ciSup_le fun M ↦ ?_)
    have h2 := hgap M.1 M.2 ω.1 ω.2
    rw [stablePcaMinimaxObj_def, stablePcaMinimaxObj_def] at h2
    linarith
  linarith

/-- **General Mirror-Prox convergence for Algorithm 1** (`\label{thm: MP conv general}` applied to
StablePCA): for `a, b, η > 0` satisfying
`η * paperMirrorProxBeta a b 0 ρmax ρmax 0 ≤ min (1 / (2 * k)) 1` with
`maxSourceOpNorm Sigma ≤ ρmax`, the averaged iterates with `ηM = η / a` and `ηω = η / b`
achieve primal-dual gap `(a * (k * log (d / k)) + b * log L) / (T * η)`. -/
theorem stablePca_mirrorProx_general {L d k T : ℕ} (hL : 0 < L) (hk0 : 0 < k) (hkd : k ≤ d)
    (hT : 0 < T) (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hSigma : ∀ l : Fin L, (Sigma l).IsSymm)
    {a b η ρmax : ℝ} (ha : 0 < a) (hb : 0 < b) (hη : 0 < η)
    (hρ : maxSourceOpNorm Sigma ≤ ρmax)
    (hηβ : η * paperMirrorProxBeta a b 0 ρmax ρmax 0 ≤ min (1 / (2 * (k : ℝ))) 1) :
    let ηM := η / a; let ηω := η / b
    let Mhat := stablePcaAvgM Sigma k ηM ηω T; let ωhat := stablePcaAvgOmega Sigma k ηM ηω T
    let ε := (a * ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ))) + b * Real.log (L : ℝ)) /
      ((T : ℝ) * η)
    (∀ M ∈ fantope d k, ∀ ω ∈ probSimplex L,
      stablePcaMinimaxObj Sigma Mhat ω - stablePcaMinimaxObj Sigma M ωhat ≤ ε) ∧
      ((⨆ M : fantope d k, traceInner (weightedCov Sigma ωhat) M.1) -
          (⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) Mhat) ≤ ε) ∧
      IsEpsNearlySaddlePoint (fantope d k) (probSimplex L) (stablePcaMinimaxObj Sigma) ε
        Mhat ωhat := by
  intro ηM ηω Mhat ωhat ε
  let S₁ : Set (Matrix (Fin d) (Fin d) ℝ) := {M | M ∈ fantope d k ∧ M.PosDef}
  let S₂ : Set (Fin L → ℝ) := posProbSimplex L
  let pair₂ : (Fin L → ℝ) → (Fin L → ℝ) → ℝ := fun u v ↦ ∑ l : Fin L, u l * v l
  let normY : (Fin L → ℝ) → ℝ := fun ω ↦ ∑ l : Fin L, |ω l|
  let zIter := stablePcaZSeq Sigma k ηM ηω; let wIter := stablePcaWSeq Sigma k ηM ηω
  have hd : 0 < d := lt_of_lt_of_le hk0 hkd
  have hρ_nn : 0 ≤ ρmax := (maxSourceOpNorm_nonneg hL Sigma).trans hρ
  have hMhat_int : Mhat ∈ S₁ := stablePcaAvgM_mem_fantope_and_posDef hk0 hkd hT hSigma ηM ηω
  have hωhat_int : ωhat ∈ S₂ := stablePcaAvgOmega_mem_posProbSimplex hL hT Sigma k ηM ηω
  have hconv := mirror_prox_conv_general_paper_of_step
    (X := Matrix (Fin d) (Fin d) ℝ) (Y := Fin L → ℝ)
    traceInner pair₂ traceInner_sub_left traceInner_sub_right
    (fun u₁ u₂ v ↦ by simp only [pair₂, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib])
    (fun u v₁ v₂ ↦ by simp only [pair₂, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib])
    matrixKLDiv simplexKLDiv Matrix.traceNorm normY
    (fun x x' ↦ by rw [show x - x' = (-1 : ℝ) • (x' - x) by rw [neg_one_smul, neg_sub],
      Matrix.traceNorm_smul, norm_neg, norm_one, one_mul])
    (fun y y' ↦ Finset.sum_congr rfl fun l _ ↦ by simp only [Pi.sub_apply, abs_sub_comm])
    (stablePcaMinimaxObj Sigma) (stablePcaGradM Sigma) (stablePcaGradOmega Sigma)
    (S₁ := S₁) (S₂ := S₂) hT (μX := 1 / (2 * (k : ℝ))) (μY := 1) (a := a) (b := b)
    (β₁₁ := 0) (β₁₂ := ρmax) (β₂₁ := ρmax) (β₂₂ := 0) (η := η)
    (R_XSq := (k : ℝ) * Real.log ((d : ℝ) / (k : ℝ))) (R_YSq := Real.log (L : ℝ))
    (by positivity) zero_lt_one ha hb le_rfl hρ_nn hρ_nn le_rfl hη hηβ zIter wIter
    (fun t _ ↦ ⟨stablePcaZSeq_fst_mem_fantope_and_posDef hk0 hkd hSigma ηM ηω t,
      stablePcaZSeq_snd_mem_posProbSimplex hL Sigma k ηM ηω t⟩)
    (fun t _ ↦ ⟨stablePcaWSeq_fst_mem_fantope_and_posDef hk0 hkd hSigma ηM ηω t,
      stablePcaWSeq_snd_mem_posProbSimplex hL Sigma k ηM ηω t⟩)
    (fun x hx x' hx' ↦ matrixKLDiv_strongConvex_fantope hk0 hx.1 hx'.1 hx'.2)
    (fun y hy y' hy' ↦ by
      have hpin := simplex_l1_sq_le_two_mul_simplexKLDiv (fun l ↦ (hy.1 l).le) hy'.1 hy.2 hy'.2
      dsimp [normY]; linarith)
    (fun z _ z' _ dx ↦ by
      have hsm := abs_traceInner_stablePcaGradM_sub_le_of_isSymm hSigma z.1 z'.1 z.2 z'.2 dx
      refine hsm.trans ?_
      rw [zero_mul, zero_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hρ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        dx.traceNorm_nonneg)
    (fun z hz z' hz' dy ↦ by
      have hsymm := (isSymm_of_mem_fantope hz.1.1).sub (isSymm_of_mem_fantope hz'.1.1)
      have hsm := abs_sum_stablePcaGradOmega_sub_mul_le Sigma hsymm z.2 z'.2 dy
      refine hsm.trans ?_
      rw [zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hρ (z.1 - z'.1).traceNorm_nonneg)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (fun t _ _ hu ↦ stablePca_mirrorStep_prox_le hL hk0 hkd hSigma ha hb
      (stablePcaZSeq_snd_mem_posProbSimplex hL Sigma k ηM ηω t) hu)
    (fun t _ _ hu ↦ stablePca_mirrorStep_prox_le hL hk0 hkd hSigma ha hb
      (stablePcaZSeq_snd_mem_posProbSimplex hL Sigma k ηM ηω t) hu)
    (fun x _ x' _ y _ ↦ (stablePcaMinimaxObj_sub_left_eq Sigma x x' y).le)
    (fun x _ y _ y' _ ↦ (stablePcaMinimaxObj_sub_right_eq Sigma x y y').le)
    (fun x hx ↦ by dsimp [zIter]; exact matrixKLDiv_initFantopeMatrix_le hd hkd hx.1)
    (fun y hy ↦ by dsimp [zIter]; exact simplexKLDiv_uniform_le_log hL (fun l ↦ (hy.1 l).le) hy.2)
    hMhat_int hωhat_int
    (fun y _ ↦ by
      simp only [stablePcaMinimaxObj_def, Mhat, stablePcaAvgM_def, traceInner_smul_right,
        traceInner_sum_right, mul_neg, Finset.sum_neg_distrib]; rfl)
    (fun x _ ↦ by
      have hlin : stablePcaMinimaxObj Sigma x ωhat =
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, stablePcaMinimaxObj Sigma x (wIter t).2 := by
        simp only [stablePcaMinimaxObj_eq_neg_sum, ωhat, stablePcaAvgOmega_apply, wIter,
          Finset.sum_neg_distrib, mul_neg, neg_inj]
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      exact hlin.ge)
  have hgap_all := stablePcaMinimaxObj_extend_boundary hL hk0 hkd Sigma hconv.1
  have hMhat_fan : Mhat ∈ fantope d k := hMhat_int.1
  have hωhat_simp : ωhat ∈ probSimplex L := posProbSimplex_subset_probSimplex L hωhat_int
  refine ⟨hgap_all, saddle_gap_from_minimaxObj_gap Sigma hMhat_fan hωhat_simp hgap_all,
    mirror_prox_isEpsNearlySaddlePoint_of_forall_sub_le (fantope d k) (probSimplex L)
      (stablePcaMinimaxObj Sigma) hMhat_fan hωhat_simp hgap_all⟩

/-- If `maxSourceOpNorm Sigma = 0`, then `Sigma l = 0`. -/
theorem eq_zero_of_maxSourceOpNorm_eq_zero {L d : ℕ}
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ}
    (h0 : maxSourceOpNorm Sigma = 0) (l : Fin L) : Sigma l = 0 := by
  have hnorm0 : Matrix.spectralNorm (Sigma l) = 0 :=
    le_antisymm (h0 ▸ spectralNorm_le_maxSourceOpNorm Sigma l)
      (Matrix.spectralNorm_nonneg (Sigma l))
  exact (Matrix.spectralNorm_eq_zero_iff (Sigma l)).mp hnorm0

/-- **Theorem 7 (`\label{thm: conv rates alg saddle}`)**: with step sizes
`ηM = stablePcaStepM Sigma k` and `ηω = stablePcaStepOmega Sigma k`, for `1 < L`, `0 < k < d`,
`0 < T`, and symmetric `Sigma`, `(Mhat, ωhat)` achieves $O(T^{-1})$ primal-dual gap
`8 * maxSourceOpNorm Sigma * k * √(k * log (d / k) * log L) / T` and is an
`ε`-nearly saddle point on `fantope d k × probSimplex L`. -/
theorem stablePca_mirrorProx_saddle_gap {L d k T : ℕ} (hL : 1 < L) (hk0 : 0 < k) (hkd : k < d)
    (hT : 0 < T) {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ}
    (hSigma : ∀ l : Fin L, (Sigma l).IsSymm) :
    let ηM := stablePcaStepM Sigma k; let ηω := stablePcaStepOmega Sigma k
    let Mhat := stablePcaAvgM Sigma k ηM ηω T; let ωhat := stablePcaAvgOmega Sigma k ηM ηω T
    let ε := 8 * maxSourceOpNorm Sigma * (k : ℝ) *
      Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) / (T : ℝ)
    ((⨆ M : fantope d k, traceInner (weightedCov Sigma ωhat) M.1) -
        (⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) Mhat) ≤ ε) ∧
      IsEpsNearlySaddlePoint (fantope d k) (probSimplex L) (stablePcaMinimaxObj Sigma) ε
        Mhat ωhat := by
  intro ηM ηω Mhat ωhat ε
  have hL0 : 0 < L := lt_trans Nat.zero_lt_one hL
  have hMhat_fan := (stablePcaAvgM_mem_fantope_and_posDef hk0 hkd.le hT hSigma ηM ηω).1
  have hωhat_simp := posProbSimplex_subset_probSimplex L
    (stablePcaAvgOmega_mem_posProbSimplex hL0 hT Sigma k ηM ηω)
  rcases (maxSourceOpNorm_nonneg hL0 Sigma).eq_or_lt with hρ0 | hρ_pos
  · have hzero := eq_zero_of_maxSourceOpNorm_eq_zero hρ0.symm
    have hgap0 : ∀ M ∈ fantope d k, ∀ ω ∈ probSimplex L,
        stablePcaMinimaxObj Sigma Mhat ω - stablePcaMinimaxObj Sigma M ωhat ≤ ε := by
      intro M _ ω _; simp [stablePcaMinimaxObj_def, weightedCov_def, hzero, ε, ← hρ0]
    exact ⟨saddle_gap_from_minimaxObj_gap Sigma hMhat_fan hωhat_simp hgap0,
      mirror_prox_isEpsNearlySaddlePoint_of_forall_sub_le (fantope d k) (probSimplex L)
        (stablePcaMinimaxObj Sigma) hMhat_fan hωhat_simp hgap0⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
    have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast hL)
    have hlogdk : 0 < Real.log ((d : ℝ) / (k : ℝ)) :=
      Real.log_pos ((one_lt_div hk_pos).mpr (by exact_mod_cast hkd))
    let a : ℝ := Real.log (L : ℝ); let b : ℝ := (k : ℝ) * Real.log ((d : ℝ) / (k : ℝ))
    let S : ℝ := (k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)
    have hS_pos : 0 < S := mul_pos (mul_pos hk_pos hlogdk) hlogL
    have hη_pos : 0 < stablePcaStepEta Sigma k := div_pos (Real.sqrt_pos.mpr hS_pos) (by positivity)
    have hgen := stablePca_mirrorProx_general hL0 hk0 hkd.le hT Sigma hSigma hlogL
      (mul_pos hk_pos hlogdk) hη_pos le_rfl
      (stablePcaStepEta_mul_paperMirrorProxBeta_le hL hk0 hkd hρ_pos)
    have hrate_eq : (a * ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ))) + b * Real.log (L : ℝ)) /
        ((T : ℝ) * stablePcaStepEta Sigma k) = ε := by
      have hnum : a * ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ))) + b * Real.log (L : ℝ) = 2 * S := by
        dsimp [a, b, S]; ring
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
      rw [hnum, stablePcaStepEta_def]
      conv_lhs => lhs; rw [← Real.mul_self_sqrt hS_pos.le]
      dsimp [ε, S]
      field_simp [hT_pos.ne', hk_pos.ne', hρ_pos.ne', (Real.sqrt_pos.mpr hS_pos).ne']; ring
    rw [hrate_eq] at hgen
    exact ⟨hgen.2.1, hgen.2.2⟩

/-- **Repaired Theorem 1 (`\label{thm: conv rates alg}`)**: with repaired step sizes
`ηM = stablePcaStepM Sigma k` and `ηω = stablePcaStepOmega Sigma k`, for `1 < L`, `0 < k < d`,
`0 < T`, and symmetric `Sigma`, `Mhat` satisfies
`0 ≤ (⨆ M : fantope d k, worstCaseExplainedVar Sigma M.1) - worstCaseExplainedVar Sigma Mhat ≤
8 * maxSourceOpNorm Sigma * k * √(k * log (d / k) * log L) / T`. -/
theorem stablePca_mirrorProx_opt_gap {L d k T : ℕ} (hL : 1 < L) (hk0 : 0 < k) (hkd : k < d)
    (hT : 0 < T) {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ}
    (hSigma : ∀ l : Fin L, (Sigma l).IsSymm) :
    let Mhat := stablePcaAvgM Sigma k (stablePcaStepM Sigma k) (stablePcaStepOmega Sigma k) T
    0 ≤ (⨆ M : fantope d k, worstCaseExplainedVar Sigma M.1) -
        worstCaseExplainedVar Sigma Mhat ∧
      (⨆ M : fantope d k, worstCaseExplainedVar Sigma M.1) -
          worstCaseExplainedVar Sigma Mhat ≤
        8 * maxSourceOpNorm Sigma * (k : ℝ) *
          Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) / (T : ℝ) := by
  intro Mhat
  let ηM := stablePcaStepM Sigma k; let ηω := stablePcaStepOmega Sigma k
  let ωhat := stablePcaAvgOmega Sigma k ηM ηω T
  have hL0 : 0 < L := lt_trans Nat.zero_lt_one hL
  have hMhat_fan := (stablePcaAvgM_mem_fantope_and_posDef hk0 hkd.le hT hSigma ηM ηω).1
  have hωhat_simp := posProbSimplex_subset_probSimplex L
    (stablePcaAvgOmega_mem_posProbSimplex hL0 hT Sigma k ηM ηω)
  have hlow := le_ciSup (bddAbove_worstCaseExplainedVar_fantope (k := k) hL0 Sigma)
    ⟨Mhat, hMhat_fan⟩
  have hsaddle := (stablePca_mirrorProx_saddle_gap hL hk0 hkd hT hSigma).1
  have hinf_eq := iInf_traceInner_weightedCov_eq_worstCaseExplainedVar hL0 Sigma Mhat
  have hsup_le : (⨆ M : fantope d k, worstCaseExplainedVar Sigma M.1) ≤
      ⨆ M : fantope d k, traceInner (weightedCov Sigma ωhat) M.1 := by
    have : Nonempty (fantope d k) := ⟨⟨Mhat, hMhat_fan⟩⟩
    exact ciSup_le fun M ↦ (worstCaseExplainedVar_le_traceInner_weightedCov Sigma M.1
      hωhat_simp).trans (le_ciSup (bddAbove_traceInner_weightedCov_fantope Sigma ωhat) M)
  refine ⟨sub_nonneg.mpr hlow, ?_⟩
  change (⨆ M : fantope d k, traceInner (weightedCov Sigma ωhat) M.1) -
      (⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) Mhat) ≤ _ at hsaddle
  linarith

/-- Joint guarantee for `stablePcaProjM` combining `\label{eq: upper bound for P_T}` with
repaired Theorem 1 (`\label{thm: conv rates alg}`). -/
theorem stablePcaProjM_opt_gap_le {L d k T : ℕ} (hL : 1 < L) (hk0 : 0 < k) (hkd : k < d)
    (hT : 0 < T) {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ}
    (hSigma : ∀ l : Fin L, (Sigma l).IsSymm) :
    let ηM := stablePcaStepM Sigma k; let ηω := stablePcaStepOmega Sigma k
    0 ≤ (⨆ Q : rankKProjectors d k, worstCaseExplainedVar Sigma Q.1) -
        worstCaseExplainedVar Sigma (stablePcaProjM Sigma k ηM ηω T) ∧
      (⨆ Q : rankKProjectors d k, worstCaseExplainedVar Sigma Q.1) -
          worstCaseExplainedVar Sigma (stablePcaProjM Sigma k ηM ηω T) ≤
        8 * maxSourceOpNorm Sigma * (k : ℝ) *
            Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) / (T : ℝ) +
          stablePcaCert Sigma k ηM ηω T := by
  intro ηM ηω
  have hcert := stablePca_projCertificate_upper_bound (lt_trans Nat.zero_lt_one hL) hkd.le
    Sigma ηM ηω T
  have hopt := stablePca_mirrorProx_opt_gap hL hk0 hkd hT hSigma
  exact ⟨hcert.1, hcert.2.trans (add_le_add_left hopt.2 _)⟩

/-- Supremum of `simplexNegEntropy` over `probSimplex L` is `0` (`0 < L`). -/
theorem simplexNegEntropy_probSimplex_sSup_eq_zero {L : ℕ} (hL : 0 < L) :
    sSup (simplexNegEntropy '' probSimplex L) = 0 := by
  let e₀ : Fin L → ℝ := Pi.single ⟨0, hL⟩ 1
  have he₀_ent : simplexNegEntropy e₀ = 0 := by
    rw [simplexNegEntropy_def]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : l = ⟨0, hL⟩
    · subst hl
      simp [e₀]
    · simp [e₀, Pi.single_eq_of_ne hl]
  refine IsGreatest.csSup_eq ⟨⟨e₀, single_mem_probSimplex ⟨0, hL⟩, he₀_ent⟩, ?_⟩
  rintro _ ⟨ω, hω, rfl⟩
  exact simplexNegEntropy_nonpos (mem_probSimplex_iff_coords.mp hω).1
    (apply_le_one_of_mem_probSimplex hω)

/-- Infimum of `simplexNegEntropy` over `probSimplex L` is `-Real.log L` (`0 < L`). -/
theorem simplexNegEntropy_probSimplex_sInf_eq_neg_log {L : ℕ} (hL : 0 < L) :
    sInf (simplexNegEntropy '' probSimplex L) = -Real.log (L : ℝ) := by
  have hu_pos := uniformWeights_mem_posProbSimplex hL
  have hu_mem : uniformWeights L ∈ probSimplex L := posProbSimplex_subset_probSimplex L hu_pos
  have hu_c := mem_probSimplex_iff_coords.mp hu_mem
  have hu_ent : simplexNegEntropy (uniformWeights L) = -Real.log (L : ℝ) := by
    have hkl := simplexKLDiv_uniform_eq hL hu_c.1 hu_c.2
    rw [← uniformWeights_def, simplexKLDiv_self] at hkl
    linarith
  refine IsLeast.csInf_eq ⟨⟨uniformWeights L, hu_mem, hu_ent⟩, ?_⟩
  rintro _ ⟨ω, hω, rfl⟩
  have hω_c := mem_probSimplex_iff_coords.mp hω
  have hkl_nn := simplexKLDiv_nonneg hω_c.1 hu_pos.1 hω_c.2 hu_pos.2
  have hkl_eq := simplexKLDiv_uniform_eq hL hω_c.1 hω_c.2
  rw [← uniformWeights_def] at hkl_eq
  linarith

/-- **Simplex negative-entropy range identity**: for `0 < L`,
$R_{\Delta^L}^2 = \sup_{\omega \in \Delta^L} \psi_2(\omega) -
\inf_{\omega \in \Delta^L} \psi_2(\omega) = \log L$. -/
theorem simplexNegEntropy_probSimplex_range_eq {L : ℕ} (hL : 0 < L) :
    sSup (simplexNegEntropy '' probSimplex L) - sInf (simplexNegEntropy '' probSimplex L) =
      Real.log (L : ℝ) := by
  rw [simplexNegEntropy_probSimplex_sSup_eq_zero hL,
    simplexNegEntropy_probSimplex_sInf_eq_neg_log hL, zero_sub, neg_neg]

end MirrorProxConvergenceRates

end Papers.arxiv_2505_00940
