module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Iannotti, Gianluca Esposito,
   Lorenzo Campos Venuti, Alioscia Hamma, "Entanglement and Stabilizer entropies of random
   bipartite pure quantum states", arXiv:2501.19261 (v1), https://arxiv.org/abs/2501.19261v1, DOI:
   https://doi.org/10.22331/q-2025-07-21-1797. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2501_19261.S8PauliSums
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.RepresentationTheory.Compact.Averaging

/-!
# Haar Moments, Variances, Typicality, and Golden-State Thresholds

This module formalizes the Haar first and second moments, variances, and Chebyshev concentration
bounds for $E_{\mathrm{lin}}$ and $M_{\mathrm{lin}}$, golden-state single-qubit optimality, the
Jensen lower bound on $\mathbb{E}_U[M_2(U \rho U^\dagger)]$, and the sharp $n \ge 5$ threshold for
$n$-fold golden product states.

## Main declarations

- `Papers.arxiv_2501_19261.bipartitePermOp`,
  `Papers.arxiv_2501_19261.haarIntegral_linearEntanglementEntropy_pureState`,
  `Papers.arxiv_2501_19261.haarVariance_linearEntanglementEntropy_pureState`,
  `Papers.arxiv_2501_19261.haarVariance_linearEntanglementEntropy_le`,
  `Papers.arxiv_2501_19261.haarMeasureReal_abs_linearEntanglementEntropy_sub_ge_le`:
  Lubkin–Page mean, Scott–Caves variance, $O(1/d^2)$ bound, and Chebyshev typicality for
  $E_{\mathrm{lin}}$.
- `Papers.arxiv_2501_19261.haarIntegral_trace_pauliQ_mul_pauliQ`,
  `Papers.arxiv_2501_19261.haarIntegral_trace_kronecker_pauliQ_pureState`,
  `Papers.arxiv_2501_19261.haarVariance_linearStabilizerEntropy_pureState`,
  `Papers.arxiv_2501_19261.haarVariance_linearStabilizerEntropy_le`,
  `Papers.arxiv_2501_19261.haarMeasureReal_abs_linearStabilizerEntropy_sub_ge_le`:
  repaired 8-copy expectation, variance $\Delta^2 M_{\mathrm{lin}}$, $O(1/d^4)$ bound, and Chebyshev
  typicality.
- `Papers.arxiv_2501_19261.goldenStateMatrix`,
  `Papers.arxiv_2501_19261.isPureStateMatrix_goldenStateMatrix`,
  `Papers.arxiv_2501_19261.linearStabilizerEntropy_le_goldenState_of_pure`,
  `Papers.arxiv_2501_19261.stabilizerRenyi2_le_goldenState_of_pure`,
  `Papers.arxiv_2501_19261.haarIntegral_stabilizerRenyi2_ge`,
  `Papers.arxiv_2501_19261.goldenStateProductMatrix`,
  `Papers.arxiv_2501_19261.goldenStateProduct_renyi2_lt_haarLower_iff`,
  `Papers.arxiv_2501_19261.goldenStateProduct_linearSE_lt_haarMean_iff`,
  `Papers.arxiv_2501_19261.goldenStateProduct_linearSE_le_haarMean_iff`:
  golden-state optimality, Jensen lower bound, and sharp $n \ge 5$ product-state thresholds.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v1`):
  - Section 2.3, Eqs. (8)–(10) (lines 290–320): Lubkin–Page mean, Scott–Caves variance,
    $M_{\mathrm{lin}}$ variance, and Chebyshev typicality.
  - Section 3, Eqs. (12)–(14) (lines 334–344): golden state, Jensen bound, and $n \ge 5$ bounds.
  - Appendix D (lines 1620–1627): 8-copy expectation and
    $\Delta^2 M_{\mathrm{lin}}$ (imported via `S8PauliSums`).

## Formalization Notes

- Section 3, Eqs. (13)–(14) (lines 339–344): golden-state product bounds hold iff $n \ge 5$
  (false for $n \in \{1, 2, 3, 4\}$, while Eq. (14) holds with equality at $n = 0$).
- Appendix D (lines 1432, 1620): $\mathbb{E}[\mathrm{Tr}((Q \otimes Q)\psi^{\otimes 8})]$ omits
  a factor $1/d^2$ (`haarIntegral_trace_pauliQ_mul_pauliQ`); Eq. (10)/(66) for
  $\Delta^2 M_{\mathrm{lin}}$ is exact.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker BigOperators

namespace Papers.arxiv_2501_19261

/-! ### Part 1: Bipartite Permutation Operators, Mean, and Variance of $E_{\mathrm{lin}}$ -/

/-- Factorized permutation operator $T_{\pi_A}^A \otimes T_{\pi_B}^B$ acting on $k$ copies of
a bipartite index space $m_A \times m_B$. -/
@[nolint defsWithUnderscore]
def bipartitePermOp (mA mB : Type*) [DecidableEq mA] [DecidableEq mB] {k : ℕ}
    (πA πB : Equiv.Perm (Fin k)) : Matrix (Fin k → mA × mB) (Fin k → mA × mB) ℂ :=
  Matrix.of fun v u ↦ if (fun i ↦ ((u (πA⁻¹ i)).1, (u (πB⁻¹ i)).2)) = v then 1 else 0

/-- Definitional unfolding of `bipartitePermOp`. -/
lemma bipartitePermOp_def (mA mB : Type*) [DecidableEq mA] [DecidableEq mB] {k : ℕ}
    (πA πB : Equiv.Perm (Fin k)) :
    bipartitePermOp mA mB πA πB =
      Matrix.of fun v u ↦ if (fun i ↦ ((u (πA⁻¹ i)).1, (u (πB⁻¹ i)).2)) = v then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `bipartitePermOp`. -/
@[simp, grind =]
lemma bipartitePermOp_apply (mA mB : Type*) [DecidableEq mA] [DecidableEq mB] {k : ℕ}
    (πA πB : Equiv.Perm (Fin k)) (v u : Fin k → mA × mB) :
    bipartitePermOp mA mB πA πB v u =
      if (fun i ↦ ((u (πA⁻¹ i)).1, (u (πB⁻¹ i)).2)) = v then 1 else 0 := by
  rfl

/-- Diagonal bipartite permutation operators coincide with `permOp (mA × mB)`. -/
theorem bipartitePermOp_diag (mA mB : Type*) [DecidableEq mA] [DecidableEq mB] {k : ℕ}
    (π : Equiv.Perm (Fin k)) :
    bipartitePermOp mA mB π π = permOp (mA × mB) π := by
  ext v u; simp [bipartitePermOp_apply, permOp_apply]

/-- Multiplication law for bipartite permutation operators:
$(T_{\pi_A}^A \otimes T_{\pi_B}^B)(T_{\sigma_A}^A \otimes T_{\sigma_B}^B) =
T_{\pi_A \sigma_A}^A \otimes T_{\pi_B \sigma_B}^B$. -/
theorem bipartitePermOp_mul (mA mB : Type*) [Fintype mA] [Fintype mB]
    [DecidableEq mA] [DecidableEq mB] {k : ℕ} (πA πB σA σB : Equiv.Perm (Fin k)) :
    bipartitePermOp mA mB πA πB * bipartitePermOp mA mB σA σB =
      bipartitePermOp mA mB (πA * σA) (πB * σB) := by
  ext v u
  simp only [Matrix.mul_apply, bipartitePermOp_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (fun i ↦ ((u (σA⁻¹ i)).1, (u (σB⁻¹ i)).2))]
  · simp only [↓reduceIte, Equiv.Perm.mul_apply, mul_inv_rev]
  · intro w _ hne; exact ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Trace of a bipartite permutation operator:
$\mathrm{Tr}(T_{\pi_A}^A \otimes T_{\pi_B}^B) = |m_A|^{c(\pi_A)} |m_B|^{c(\pi_B)}$. -/
theorem trace_bipartitePermOp (mA mB : Type*) [Fintype mA] [Fintype mB]
    [DecidableEq mA] [DecidableEq mB] {k : ℕ} (πA πB : Equiv.Perm (Fin k)) :
    (bipartitePermOp mA mB πA πB).trace =
      (Fintype.card mA : ℂ) ^ πA.partition.parts.card *
        (Fintype.card mB : ℂ) ^ πB.partition.parts.card := by
  let e : (Fin k → mA × mB) ≃ (Fin k → mA) × (Fin k → mB) :=
    { toFun := fun v ↦ (fun i ↦ (v i).1, fun i ↦ (v i).2)
      invFun := fun p i ↦ (p.1 i, p.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have htr : (bipartitePermOp mA mB πA πB).trace =
      (permOp mA πA).trace * (permOp mB πB).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, bipartitePermOp_apply, permOp_apply]
    rw [Fintype.sum_equiv e _ (fun p ↦
      (if (fun i ↦ p.1 (πA⁻¹ i)) = p.1 then (1 : ℂ) else 0) *
        (if (fun i ↦ p.2 (πB⁻¹ i)) = p.2 then 1 else 0)) (fun v ↦ by
      have hiff : ((fun i ↦ ((v (πA⁻¹ i)).1, (v (πB⁻¹ i)).2)) = v) ↔
          ((fun i ↦ (v (πA⁻¹ i)).1) = (fun i ↦ (v i).1) ∧
            (fun i ↦ (v (πB⁻¹ i)).2) = (fun i ↦ (v i).2)) := by
        simp only [funext_iff, Prod.ext_iff, forall_and]
      dsimp only [e, Equiv.coe_fn_mk]
      simp only [hiff, ite_and]
      split_ifs <;> simp)]
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_mul_sum Finset.univ Finset.univ
      (fun p1 : Fin k → mA ↦ if (fun i ↦ p1 (πA⁻¹ i)) = p1 then (1 : ℂ) else 0)
      (fun p2 : Fin k → mB ↦ if (fun i ↦ p2 (πB⁻¹ i)) = p2 then (1 : ℂ) else 0)).symm
  rw [htr, trace_permOp_eq_card_pow_parts_card, trace_permOp_eq_card_pow_parts_card]

private lemma trace_bipartitePermOp_mul_kroneckerPower {mA mB : Type*} [Fintype mA] [Fintype mB]
    [DecidableEq mA] [DecidableEq mB] {k : ℕ} (πA πB : Equiv.Perm (Fin k))
    (σ : Matrix (mA × mB) (mA × mB) ℂ) :
    (bipartitePermOp mA mB πA πB * σ.kroneckerPower (Fin k)).trace =
      ∑ v : Fin k → mA × mB, ∏ i : Fin k, σ ((v (πA i)).1, (v (πB i)).2) (v i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, bipartitePermOp_apply,
    Matrix.kroneckerPower_apply, ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hcond : ∀ w : Fin k → mA × mB,
      ((fun i ↦ ((w (πA⁻¹ i)).1, (w (πB⁻¹ i)).2)) = v) ↔
        w = fun i ↦ ((v (πA i)).1, (v (πB i)).2) := fun w ↦ by
    constructor
    · intro h; funext i
      have hA : (w i).1 = (v (πA i)).1 := by simpa using congrArg Prod.fst (congrFun h (πA i))
      have hB : (w i).2 = (v (πB i)).2 := by simpa using congrArg Prod.snd (congrFun h (πB i))
      exact Prod.ext hA hB
    · intro h; subst h; funext i; simp
  simp_rw [hcond]; simp

/-- Subsystem purity as a 2-copy bipartite permutation trace:
$\mathrm{Tr}((\mathrm{Tr}_B \sigma)^2) =
\mathrm{Tr}((T_{(01)}^A \otimes I_B^{\otimes 2}) \sigma^{\otimes 2})$. -/
theorem trace_partialTraceRight_sq_eq_bipartitePermOp {mA mB : Type*} [Fintype mA] [Fintype mB]
    [DecidableEq mA] [DecidableEq mB] (σ : Matrix (mA × mB) (mA × mB) ℂ) :
    (σ.partialTraceRight * σ.partialTraceRight).trace =
      (bipartitePermOp mA mB (Equiv.swap 0 1) 1 * σ.kroneckerPower (Fin 2)).trace := by
  rw [trace_bipartitePermOp_mul_kroneckerPower]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.partialTraceRight_apply,
    Fin.prod_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Finset.sum_mul, Finset.mul_sum]
  let e : (Fin 2 → mA × mB) ≃ mA × mA × mB × mB :=
    { toFun := fun v ↦ ((v 1).1, (v 0).1, (v 0).2, (v 1).2)
      invFun := fun p i ↦ if i = 0 then (p.2.1, p.2.2.1) else (p.1, p.2.2.2)
      left_inv := fun v ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  symm
  refine (Fintype.sum_equiv e _ (fun p : mA × mA × mB × mB ↦
    σ (p.1, p.2.2.1) (p.2.1, p.2.2.1) * σ (p.2.1, p.2.2.2) (p.1, p.2.2.2))
    (fun _ ↦ rfl)).trans ?_
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]

/-- Squared subsystem purity as a 4-copy bipartite permutation trace:
$\mathrm{Tr}((\mathrm{Tr}_B \sigma)^2)^2 =
\mathrm{Tr}((T_{(01)(23)}^A \otimes I_B^{\otimes 4}) \sigma^{\otimes 4})$. -/
theorem trace_partialTraceRight_sq_sq_eq_bipartitePermOp {mA mB : Type*} [Fintype mA] [Fintype mB]
    [DecidableEq mA] [DecidableEq mB] (σ : Matrix (mA × mB) (mA × mB) ℂ) :
    ((σ.partialTraceRight * σ.partialTraceRight).trace) ^ 2 =
      (bipartitePermOp mA mB (Equiv.swap 0 1 * Equiv.swap 2 3) 1 *
        σ.kroneckerPower (Fin 4)).trace := by
  rw [sq, trace_partialTraceRight_sq_eq_bipartitePermOp, trace_bipartitePermOp_mul_kroneckerPower,
    trace_bipartitePermOp_mul_kroneckerPower]
  let e : (Fin 4 → mA × mB) ≃ (Fin 2 → mA × mB) × (Fin 2 → mA × mB) :=
    { toFun := fun v ↦ (fun i ↦ v ⟨i.1, by omega⟩, fun i ↦ v ⟨i.1 + 2, by omega⟩)
      invFun := fun p i ↦ if hi : i.1 < 2 then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - 2, by omega⟩
      left_inv := fun v ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by funext i; fin_cases i <;> rfl)
        (by funext i; fin_cases i <;> rfl) }
  have h01 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 = 1 := by decide
  have h10 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 0 := by decide
  have h23 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 := by decide
  have h32 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 := by decide
  symm
  refine (Fintype.sum_equiv e _ (fun p : (Fin 2 → mA × mB) × (Fin 2 → mA × mB) ↦
    (∏ i : Fin 2, σ ((p.1 (Equiv.swap 0 1 i)).1, (p.1 i).2) (p.1 i)) *
      (∏ i : Fin 2, σ ((p.2 (Equiv.swap 0 1 i)).1, (p.2 i).2) (p.2 i))) ?_).trans ?_
  · intro v
    simp only [Fin.prod_univ_four, Fin.prod_univ_two, Equiv.Perm.one_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, e, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one]
    rw [h01, h10, h23, h32]; exact mul_assoc _ _ _
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul_sum, Equiv.Perm.one_apply]

private lemma continuous_kroneckerPower {m α : Type*} [TopologicalSpace α]
    {f : α → Matrix m m ℂ} (hf : Continuous f) (k : ℕ) :
    Continuous (fun x ↦ (f x).kroneckerPower (Fin k)) :=
  continuous_matrix fun σ τ ↦ by
    simp only [Matrix.kroneckerPower_apply]
    exact continuous_finsetProd _ fun i _ ↦ hf.matrix_elem (σ i) (τ i)

private lemma memLp_two_of_continuous {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {f : G → ℝ} (hf : Continuous f) :
    MemLp f 2 (TauCeti.haarProb G) := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact TauCeti.integrable_continuousMap G ⟨_, hf.pow 2⟩

private lemma continuous_linearEntanglementEntropy_unitaryConj
    {mA mB : Type*} [Fintype mA] [Fintype mB] [DecidableEq mA] [DecidableEq mB]
    (ρ : Matrix (mA × mB) (mA × mB) ℂ) :
    Continuous (fun U : Matrix.unitaryGroup (mA × mB) ℂ ↦
      linearEntanglementEntropy (unitaryConj U ρ)) := by
  have hU : Continuous (fun U : Matrix.unitaryGroup (mA × mB) ℂ ↦ unitaryConj U ρ) := by
    simpa only [unitaryConj_def] using Matrix.continuous_unitaryGroup_conj ρ
  have hpt : Continuous (fun U : Matrix.unitaryGroup (mA × mB) ℂ ↦
      (unitaryConj U ρ).partialTraceRight) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [Matrix.partialTraceRight_apply]
    exact continuous_finsetSum _ fun k _ ↦ hU.matrix_elem (i, k) (j, k)
  exact continuous_const.sub (Complex.continuous_re.comp (hpt.mul hpt).matrix_trace)

private lemma haarIntegral_re_of_trace_kroneckerPower
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (k : ℕ) (O : Matrix (Fin k → m) (Fin k → m) ℂ)
    {ρ : Matrix m m ℂ} (hρ : IsPureStateMatrix ρ)
    (f : Matrix.unitaryGroup m ℂ → ℝ)
    (hf : ∀ U, (f U : ℂ) = (O * (unitaryConj U ρ).kroneckerPower (Fin k)).trace)
    {r : ℝ} (hr : (∏ i ∈ Finset.range k, ((Fintype.card m : ℂ) + i))⁻¹ *
      ∑ π : Equiv.Perm (Fin k), (O * permOp m π).trace = (r : ℂ)) :
    (∫ U : Matrix.unitaryGroup m ℂ, f U ∂TauCeti.haarProb (Matrix.unitaryGroup m ℂ)) = r := by
  have hU : Continuous (fun U : Matrix.unitaryGroup m ℂ ↦ unitaryConj U ρ) := by
    simpa only [unitaryConj_def] using Matrix.continuous_unitaryGroup_conj ρ
  have hintC : Integrable (fun U : Matrix.unitaryGroup m ℂ ↦
      (O * (unitaryConj U ρ).kroneckerPower (Fin k)).trace)
      (TauCeti.haarProb (Matrix.unitaryGroup m ℂ)) :=
    TauCeti.integrable_continuousMap _
      ⟨_, (continuous_const.mul (continuous_kroneckerPower hU k)).matrix_trace⟩
  have hC := haarIntegral_trace_mul_kroneckerPower_pureState k O hρ
  rw [hr] at hC
  have hre := Complex.reCLM.integral_comp_comm hintC
  have hlhs :
      (∫ U : Matrix.unitaryGroup m ℂ, f U ∂TauCeti.haarProb (Matrix.unitaryGroup m ℂ)) =
      (∫ U : Matrix.unitaryGroup m ℂ,
        Complex.reCLM ((O * (unitaryConj U ρ).kroneckerPower (Fin k)).trace)
          ∂TauCeti.haarProb (Matrix.unitaryGroup m ℂ)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
      dsimp only; rw [Complex.reCLM_apply, ← hf U, Complex.ofReal_re])
  rw [hlhs, hre, hC, Complex.reCLM_apply, Complex.ofReal_re]

private lemma re_trace_partialTraceRight_sq_eq {mA mB : Type*} [Fintype mA] [Fintype mB]
    {σ : Matrix (mA × mB) (mA × mB) ℂ} (hσ : σ.IsHermitian) :
    (((σ.partialTraceRight * σ.partialTraceRight).trace).re : ℂ) =
      (σ.partialTraceRight * σ.partialTraceRight).trace := by
  have hA : σ.partialTraceRight.IsHermitian := by
    ext i j; simp [Matrix.partialTraceRight_apply, hσ.apply]
  have hAA : (σ.partialTraceRight * σ.partialTraceRight).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq]
  have him : (σ.partialTraceRight * σ.partialTraceRight).trace.im = 0 := by
    have hc : star (σ.partialTraceRight * σ.partialTraceRight).trace =
        (σ.partialTraceRight * σ.partialTraceRight).trace := by
      rw [← Matrix.trace_conjTranspose, hAA.eq]
    exact Complex.conj_eq_iff_im.mp hc
  exact Complex.ext rfl him.symm

/-! #### Fast $S_4$ Cycle-Count Reduction for Scott–Caves -/

private abbrev Perm4T := Fin 4 × Fin 4 × Fin 4 × Fin 4

private def tApp (p : Perm4T) (i : Fin 4) : Fin 4 :=
  match i.1 with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | _ => p.2.2.2

private def tMul (p q : Perm4T) : Perm4T :=
  (tApp p (tApp q 0), tApp p (tApp q 1), tApp p (tApp q 2), tApp p (tApp q 3))

private def tFindPre (p : Perm4T) (y : Fin 4) : Fin 4 :=
  if p.1 = y then 0 else if p.2.1 = y then 1 else if p.2.2.1 = y then 2 else 3

private def tInv (p : Perm4T) : Perm4T :=
  (tFindPre p 0, tFindPre p 1, tFindPre p 2, tFindPre p 3)

private def isPerm4T (p : Perm4T) : Bool :=
  decide (tMul p (tInv p) = (0, 1, 2, 3) ∧ tMul (tInv p) p = (0, 1, 2, 3))

private lemma tApp_eq_of_tMul_id {p q : Perm4T} (h : tMul p q = (0, 1, 2, 3)) (x : Fin 4) :
    tApp p (tApp q x) = x := by
  fin_cases x <;> first
  | exact congrArg Prod.fst h | exact congrArg (fun r : Perm4T ↦ r.2.1) h
  | exact congrArg (fun r : Perm4T ↦ r.2.2.1) h | exact congrArg (fun r : Perm4T ↦ r.2.2.2) h

private def s4PermOfT (p : Perm4T) : Equiv.Perm (Fin 4) :=
  if hp : isPerm4T p = true then
    { toFun := tApp p, invFun := tApp (tInv p)
      left_inv := tApp_eq_of_tMul_id ((decide_eq_true_eq.mp hp).2)
      right_inv := tApp_eq_of_tMul_id ((decide_eq_true_eq.mp hp).1) }
  else 1

private def permToT (π : Equiv.Perm (Fin 4)) : Perm4T := (π 0, π 1, π 2, π 3)

private lemma tApp_permToT (σ : Equiv.Perm (Fin 4)) (x : Fin 4) : tApp (permToT σ) x = σ x := by
  fin_cases x <;> rfl

private lemma permToT_mul (σ π : Equiv.Perm (Fin 4)) :
    permToT (σ * π) = tMul (permToT σ) (permToT π) := by
  conv_rhs => simp only [tMul, tApp_permToT]
  rfl

private lemma permToT_inj : Function.Injective permToT := fun σ τ h ↦
  Equiv.ext fun x ↦ by rw [← tApp_permToT σ x, ← tApp_permToT τ x, h]

private lemma permToT_s4PermOfT {p : Perm4T} (hp : isPerm4T p = true) :
    permToT (s4PermOfT p) = p := by simp only [s4PermOfT, hp, ↓reduceDIte]; rfl

private def tTag (p : Perm4T) : Fin 5 :=
  let f := (if p.1 = 0 then 1 else 0) + (if p.2.1 = 1 then 1 else 0) +
    (if p.2.2.1 = 2 then 1 else 0) + (if p.2.2.2 = 3 then 1 else 0)
  match f with | 4 => 0 | 2 => 1 | 1 => 3 | _ => if tMul p p = (0, 1, 2, 3) then 2 else 4

private def s4RepT : Fin 5 → Perm4T
  | 0 => (0,1,2,3) | 1 => (0,1,3,2) | 2 => (1,0,3,2) | 3 => (0,2,3,1) | 4 => (1,2,3,0)

private def s4Reps : Fin 5 → Equiv.Perm (Fin 4)
  | 0 => 1 | 1 => Equiv.swap 2 3 | 2 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 3 => Equiv.swap 1 3 * Equiv.swap 1 2 | 4 => List.formPerm [0, 1, 2, 3]

private def s4RepCard : Fin 5 → ℕ
  | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 2 | 4 => 1

private def s4Tuples : List Perm4T :=
  [ (0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
    (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
    (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
    (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0) ]

private lemma s4Tuples_ok :
    s4Tuples.Nodup ∧ s4Tuples.length = 24 ∧ s4Tuples.all isPerm4T = true ∧
    s4Tuples.all (fun p ↦
      s4Tuples.any (fun g ↦ decide (tMul g (s4RepT (tTag p)) = tMul p g))) = true := by
  decide

private lemma s4Perms_nodup : (s4Tuples.map s4PermOfT).Nodup := by
  refine List.Nodup.of_map permToT ?_
  have hmap : (s4Tuples.map s4PermOfT).map permToT = s4Tuples := by
    rw [List.map_map]
    exact (List.map_congr_left fun p hp ↦
      permToT_s4PermOfT (List.all_eq_true.mp s4Tuples_ok.2.2.1 p hp)).trans (List.map_id _)
  rw [hmap]; exact s4Tuples_ok.1

private lemma s4Perms_univ : (s4Tuples.map s4PermOfT).toFinset = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [List.toFinset_card_of_nodup s4Perms_nodup, List.length_map, s4Tuples_ok.2.1,
    Fintype.card_perm, Fintype.card_fin]
  decide

private lemma s4Reps_cycleType :
    ∀ t : Fin 5, (s4Reps t).cycleType = match t with
      | 0 => 0 | 1 => {2} | 2 => {2, 2} | 3 => {3} | 4 => {4}
  | ⟨0, _⟩ => by simp [s4Reps]
  | ⟨1, _⟩ => by
    change (Equiv.swap (2 : Fin 4) 3).cycleType = {2}
    exact Equiv.Perm.isSwap_iff_cycleType.mp (by rw [Equiv.Perm.swap_isSwap_iff]; decide)
  | ⟨2, _⟩ => Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)
  | ⟨3, _⟩ =>
    (Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)).cycleType
  | ⟨4, _⟩ => by
    have hcyc : (List.formPerm [(0 : Fin 4), 1, 2, 3]).IsCycle :=
      List.isCycle_formPerm (by decide) (by decide)
    have hsupp : (List.formPerm [(0 : Fin 4), 1, 2, 3]).support = Finset.univ := by
      rw [List.support_formPerm_of_nodup _ (by decide) (by decide)]; decide
    change (List.formPerm [(0 : Fin 4), 1, 2, 3]).cycleType = {4}
    rw [hcyc.cycleType, hsupp]; decide

private lemma perm_parts_card_eq_tag (π : Equiv.Perm (Fin 4)) :
    π.partition.parts.card = s4RepCard (tTag (permToT π)) := by
  have hmem : π ∈ s4Tuples.map s4PermOfT :=
    List.mem_toFinset.mp (s4Perms_univ.symm ▸ Finset.mem_univ π)
  rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
  have hpt : permToT (s4PermOfT p) = p :=
    permToT_s4PermOfT (List.all_eq_true.mp s4Tuples_ok.2.2.1 p hp)
  obtain ⟨g, hg, hconj⟩ := List.any_eq_true.mp (List.all_eq_true.mp s4Tuples_ok.2.2.2 p hp)
  have hgt : permToT (s4PermOfT g) = g :=
    permToT_s4PermOfT (List.all_eq_true.mp s4Tuples_ok.2.2.1 g hg)
  have hrep : permToT (s4Reps (tTag p)) = s4RepT (tTag p) :=
    (by decide : ∀ u : Fin 5, permToT (s4Reps u) = s4RepT u) (tTag p)
  have hmul : s4PermOfT g * s4Reps (tTag p) = s4PermOfT p * s4PermOfT g := by
    apply permToT_inj; rw [permToT_mul, permToT_mul, hgt, hpt, hrep]
    exact decide_eq_true_eq.mp hconj
  have hpart := Equiv.Perm.partition_eq_of_isConj.mp
    (isConj_iff.mpr ⟨s4PermOfT g, mul_inv_eq_of_eq_mul hmul⟩)
  rw [hpt, ← hpart, Equiv.Perm.parts_partition, Multiset.card_add, Multiset.card_replicate,
    Fintype.card_fin, ← Equiv.Perm.sum_cycleType, s4Reps_cycleType]
  generalize tTag p = u; fin_cases u <;> decide

private lemma sum_perm_fin4_bipartite_cycles (dA dB : ℂ) :
    ∑ σ : Equiv.Perm (Fin 4),
      dA ^ ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) * σ).partition.parts.card *
        dB ^ σ.partition.parts.card =
      dA ^ 2 * dB ^ 4 + 2 * dA ^ 3 * dB ^ 3 + dA ^ 4 * dB ^ 2 +
        4 * dA * dB ^ 3 + 10 * dA ^ 2 * dB ^ 2 + 4 * dA ^ 3 * dB + 2 * dA * dB := by
  have hπ : permToT (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) = (1, 0, 3, 2) := by decide
  rw [← s4Perms_univ, List.sum_toFinset _ s4Perms_nodup, List.map_map,
    ← List.sum_toFinset _ s4Tuples_ok.1]
  simp only [Function.comp_def]
  have hterm : ∀ p ∈ s4Tuples.toFinset,
      dA ^ ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) * s4PermOfT p).partition.parts.card *
        dB ^ (s4PermOfT p).partition.parts.card =
      dA ^ s4RepCard (tTag (tMul (1, 0, 3, 2) p)) * dB ^ s4RepCard (tTag p) := fun p hp ↦ by
    have hp_ok := List.all_eq_true.mp s4Tuples_ok.2.2.1 p (List.mem_toFinset.mp hp)
    rw [perm_parts_card_eq_tag, perm_parts_card_eq_tag, permToT_mul, hπ,
      permToT_s4PermOfT hp_ok]
  rw [Finset.sum_congr rfl hterm, List.sum_toFinset _ s4Tuples_ok.1]
  have hlist :
      (s4Tuples.map fun p ↦
        (s4RepCard (tTag (tMul (1, 0, 3, 2) p)), s4RepCard (tTag p))) =
      [(2, 4), (3, 3), (1, 3), (2, 2), (2, 2), (1, 3), (3, 3), (4, 2), (2, 2), (3, 1), (3, 1),
       (2, 2), (2, 2), (3, 1), (1, 3), (2, 2), (2, 2), (1, 1), (3, 1), (2, 2), (2, 2), (1, 3),
       (1, 1), (2, 2)] := by decide
  have hmap :
      (s4Tuples.map fun p ↦
          dA ^ s4RepCard (tTag (tMul (1, 0, 3, 2) p)) * dB ^ s4RepCard (tTag p)) =
        (s4Tuples.map fun p ↦
            (s4RepCard (tTag (tMul (1, 0, 3, 2) p)), s4RepCard (tTag p))).map
          fun ab ↦ dA ^ ab.1 * dB ^ ab.2 := by rw [List.map_map]; rfl
  rw [hmap, hlist]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_one, add_zero]
  ring

/-- Exact Haar average of subsystem purity
$\mathbb{E}_U[\mathrm{Pur}(\mathrm{Tr}_B(U \rho U^\dagger))] = \frac{d_A + d_B}{d_A d_B + 1}$
for any pure state $\rho$. -/
theorem haarIntegral_purity_partialTraceRight_pureState
    {mA mB : Type*} [Fintype mA] [Fintype mB] [DecidableEq mA] [DecidableEq mB]
    [Nonempty mA] [Nonempty mB] {ρ : Matrix (mA × mB) (mA × mB) ℂ} (hρ : IsPureStateMatrix ρ) :
    (∫ U : Matrix.unitaryGroup (mA × mB) ℂ,
      (unitaryConj U ρ).partialTraceRight.purity
        ∂TauCeti.haarProb (Matrix.unitaryGroup (mA × mB) ℂ)) =
      (Fintype.card mA + Fintype.card mB : ℝ) /
        (Fintype.card mA * Fintype.card mB + 1) := by
  let O := bipartitePermOp mA mB (Equiv.swap (0 : Fin 2) 1) 1
  refine haarIntegral_re_of_trace_kroneckerPower 2 O hρ _ (fun U ↦ ?_) ?_
  · rw [Matrix.purity_def, RCLike.re_to_complex,
      re_trace_partialTraceRight_sq_eq (hρ.unitaryConj U).1,
      trace_partialTraceRight_sq_eq_bipartitePermOp]
  · rw [Finset.prod_range_succ, Finset.prod_range_one, Fintype.card_prod]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
      ext π; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (π 0).1 = 0
      · left; ext x; fin_cases x
        · exact h0
        · have h1 := π.injective.ne (by decide : (1 : Fin 2) ≠ 0)
          have hne : (π 1).1 ≠ 0 := fun h ↦ h1 (Fin.ext (h.trans h0.symm))
          have hlt := (π 1).2; change (π 1).1 = 1; omega
      · right; have h01 : (π 0).1 = 1 := by have hlt := (π 0).2; omega
        ext x; fin_cases x
        · change (π 0).1 = (Equiv.swap (0 : Fin 2) 1 0).1
          rw [Equiv.swap_apply_left]; exact h01
        · have h1 := π.injective.ne (by decide : (1 : Fin 2) ≠ 0)
          have hne : (π 1).1 ≠ 1 := fun h ↦ h1 (Fin.ext (h.trans h01.symm))
          have hlt := (π 1).2; change (π 1).1 = (Equiv.swap (0 : Fin 2) 1 1).1
          rw [Equiv.swap_apply_right]; change (π 1).1 = 0; omega
    have hsum2 : ∑ π : Equiv.Perm (Fin 2), (O * permOp (mA × mB) π).trace =
        (Fintype.card mA : ℂ) * (Fintype.card mB : ℂ) *
          (Fintype.card mA + Fintype.card mB) := by
      rw [huniv, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
      simp only [O, ← bipartitePermOp_diag, bipartitePermOp_mul, mul_one, one_mul,
        Equiv.swap_mul_self, trace_bipartitePermOp]
      have hc1 : (1 : Equiv.Perm (Fin 2)).partition.parts.card = 2 := by
        rw [Equiv.Perm.parts_partition, Equiv.Perm.cycleType_one, Multiset.zero_add,
          Equiv.Perm.support_one, Finset.card_empty, Fintype.card_fin, Nat.sub_zero,
          Multiset.card_replicate]
      have hc2 : (Equiv.swap (0 : Fin 2) 1).partition.parts.card = 1 := by
        rw [Equiv.Perm.parts_partition,
          Equiv.Perm.isSwap_iff_cycleType.mp (by rw [Equiv.Perm.swap_isSwap_iff]; decide),
          Equiv.Perm.support_swap (by decide), Finset.card_pair (by decide), Fintype.card_fin]
        simp
      rw [hc1, hc2]; ring
    rw [hsum2]
    have hd : (Fintype.card mA : ℂ) * (Fintype.card mB : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hd1 : (Fintype.card mA : ℂ) * (Fintype.card mB : ℂ) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (Fintype.card mA * Fintype.card mB)
    push_cast; simp only [add_zero]; field_simp [hd, hd1]

/-- **Lubkin–Page mean of linear entanglement entropy** (Section 2.3, Eq. 8):
$\mathbb{E}_U[E_{\mathrm{lin}}(U \rho U^\dagger)] = 1 - \frac{d_A + d_B}{d_A d_B + 1}$. -/
theorem haarIntegral_linearEntanglementEntropy_pureState
    {mA mB : Type*} [Fintype mA] [Fintype mB] [DecidableEq mA] [DecidableEq mB]
    [Nonempty mA] [Nonempty mB] {ρ : Matrix (mA × mB) (mA × mB) ℂ} (hρ : IsPureStateMatrix ρ) :
    (∫ U : Matrix.unitaryGroup (mA × mB) ℂ,
      linearEntanglementEntropy (unitaryConj U ρ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (mA × mB) ℂ)) =
      1 - (Fintype.card mA + Fintype.card mB : ℝ) /
        (Fintype.card mA * Fintype.card mB + 1) := by
  simp_rw [linearEntanglementEntropy_def]
  have hint : Integrable (fun U : Matrix.unitaryGroup (mA × mB) ℂ ↦
      (unitaryConj U ρ).partialTraceRight.purity)
      (TauCeti.haarProb (Matrix.unitaryGroup (mA × mB) ℂ)) := by
    have heq : (fun U : Matrix.unitaryGroup (mA × mB) ℂ ↦
        (unitaryConj U ρ).partialTraceRight.purity) =
        fun U ↦ 1 - linearEntanglementEntropy (unitaryConj U ρ) :=
      funext fun U ↦ by rw [linearEntanglementEntropy_def]; ring
    rw [heq]
    exact TauCeti.integrable_continuousMap _
      ⟨_, continuous_const.sub (continuous_linearEntanglementEntropy_unitaryConj ρ)⟩
  rw [MeasureTheory.integral_sub (integrable_const _) hint, MeasureTheory.integral_const,
    smul_eq_mul, Measure.real_def, Matrix.haarProb_unitaryGroup_univ, ENNReal.toReal_one, one_mul,
    haarIntegral_purity_partialTraceRight_pureState hρ]

/-- Exact second Haar moment of subsystem purity
$\mathbb{E}_U[\mathrm{Pur}(\mathrm{Tr}_B(U \rho U^\dagger))^2]$ for any pure state $\rho$. -/
theorem haarIntegral_purity_partialTraceRight_sq_pureState
    {mA mB : Type*} [Fintype mA] [Fintype mB] [DecidableEq mA] [DecidableEq mB]
    [Nonempty mA] [Nonempty mB] {ρ : Matrix (mA × mB) (mA × mB) ℂ} (hρ : IsPureStateMatrix ρ) :
    (∫ U : Matrix.unitaryGroup (mA × mB) ℂ,
      (unitaryConj U ρ).partialTraceRight.purity ^ 2
        ∂TauCeti.haarProb (Matrix.unitaryGroup (mA × mB) ℂ)) =
      let dA : ℝ := Fintype.card mA; let dB : ℝ := Fintype.card mB; let d : ℝ := dA * dB
      (dA ^ 2 * dB ^ 4 + 2 * dA ^ 3 * dB ^ 3 + dA ^ 4 * dB ^ 2 +
        4 * dA * dB ^ 3 + 10 * dA ^ 2 * dB ^ 2 + 4 * dA ^ 3 * dB + 2 * dA * dB) /
        (d * (d + 1) * (d + 2) * (d + 3)) := by
  let O := bipartitePermOp mA mB (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) 1
  refine haarIntegral_re_of_trace_kroneckerPower 4 O hρ _ (fun U ↦ ?_) ?_
  · rw [Matrix.purity_def, RCLike.re_to_complex, Complex.ofReal_pow,
      re_trace_partialTraceRight_sq_eq (hρ.unitaryConj U).1,
      trace_partialTraceRight_sq_sq_eq_bipartitePermOp]
  · rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_one, Fintype.card_prod]
    have hsum : ∑ π : Equiv.Perm (Fin 4), (O * permOp (mA × mB) π).trace =
        (Fintype.card mA : ℂ) ^ 2 * (Fintype.card mB : ℂ) ^ 4 +
          2 * (Fintype.card mA : ℂ) ^ 3 * (Fintype.card mB : ℂ) ^ 3 +
          (Fintype.card mA : ℂ) ^ 4 * (Fintype.card mB : ℂ) ^ 2 +
          4 * (Fintype.card mA : ℂ) * (Fintype.card mB : ℂ) ^ 3 +
          10 * (Fintype.card mA : ℂ) ^ 2 * (Fintype.card mB : ℂ) ^ 2 +
          4 * (Fintype.card mA : ℂ) ^ 3 * (Fintype.card mB : ℂ) +
          2 * (Fintype.card mA : ℂ) * (Fintype.card mB : ℂ) := by
      simp_rw [O, ← bipartitePermOp_diag, bipartitePermOp_mul, one_mul, trace_bipartitePermOp]
      exact sum_perm_fin4_bipartite_cycles (Fintype.card mA : ℂ) (Fintype.card mB : ℂ)
    rw [hsum]; push_cast; simp only [add_zero]; rw [div_eq_inv_mul]

/-- **Scott–Caves variance of linear entanglement entropy** (Section 2.3, Eq. 9):
$\Delta^2 E_{\mathrm{lin}} = \frac{2(d_A^2 - 1)(d_B^2 - 1)}{(d + 1)^2 (d + 2)(d + 3)}$
where $d = d_A d_B$. -/
theorem haarVariance_linearEntanglementEntropy_pureState
    {mA mB : Type*} [Fintype mA] [Fintype mB] [DecidableEq mA] [DecidableEq mB]
    [Nonempty mA] [Nonempty mB] {ρ : Matrix (mA × mB) (mA × mB) ℂ} (hρ : IsPureStateMatrix ρ) :
    ProbabilityTheory.variance
        (fun U : Matrix.unitaryGroup (mA × mB) ℂ ↦
          linearEntanglementEntropy (unitaryConj U ρ))
        (TauCeti.haarProb (Matrix.unitaryGroup (mA × mB) ℂ)) =
      let dA : ℝ := Fintype.card mA; let dB : ℝ := Fintype.card mB; let d : ℝ := dA * dB
      2 * (dA ^ 2 - 1) * (dB ^ 2 - 1) / ((d + 1) ^ 2 * (d + 2) * (d + 3)) := by
  have hc : Continuous (fun U : Matrix.unitaryGroup (mA × mB) ℂ ↦
      (unitaryConj U ρ).partialTraceRight.purity) := by
    have heq : (fun U : Matrix.unitaryGroup (mA × mB) ℂ ↦
        (unitaryConj U ρ).partialTraceRight.purity) =
        fun U ↦ 1 - linearEntanglementEntropy (unitaryConj U ρ) :=
      funext fun U ↦ by rw [linearEntanglementEntropy_def]; ring
    rw [heq]; exact continuous_const.sub (continuous_linearEntanglementEntropy_unitaryConj ρ)
  have hvar :
      ProbabilityTheory.variance
          (fun U : Matrix.unitaryGroup (mA × mB) ℂ ↦
            linearEntanglementEntropy (unitaryConj U ρ))
          (TauCeti.haarProb (Matrix.unitaryGroup (mA × mB) ℂ)) =
        ProbabilityTheory.variance
          (fun U : Matrix.unitaryGroup (mA × mB) ℂ ↦
            (unitaryConj U ρ).partialTraceRight.purity)
          (TauCeti.haarProb (Matrix.unitaryGroup (mA × mB) ℂ)) := by
    simp_rw [linearEntanglementEntropy_def]
    exact ProbabilityTheory.variance_const_sub hc.aestronglyMeasurable 1
  rw [hvar, ProbabilityTheory.variance_eq_sub (memLp_two_of_continuous hc)]
  change (∫ U, (unitaryConj U ρ).partialTraceRight.purity ^ 2 ∂_) -
      (∫ U, (unitaryConj U ρ).partialTraceRight.purity ∂_) ^ 2 = _
  rw [haarIntegral_purity_partialTraceRight_sq_pureState hρ,
    haarIntegral_purity_partialTraceRight_pureState hρ]
  have hdA : (0 : ℝ) < Fintype.card mA := Nat.cast_pos.mpr Fintype.card_pos
  have hdB : (0 : ℝ) < Fintype.card mB := Nat.cast_pos.mpr Fintype.card_pos
  dsimp only; field_simp [hdA.ne', hdB.ne']; ring

/-- Upper bound $\Delta^2 E_{\mathrm{lin}} \le \frac{2}{d^2}$ ($O(1/d^2)$, Section 2.3, Eq. 9). -/
theorem haarVariance_linearEntanglementEntropy_le
    {mA mB : Type*} [Fintype mA] [Fintype mB] [DecidableEq mA] [DecidableEq mB]
    [Nonempty mA] [Nonempty mB] {ρ : Matrix (mA × mB) (mA × mB) ℂ} (hρ : IsPureStateMatrix ρ) :
    ProbabilityTheory.variance
        (fun U : Matrix.unitaryGroup (mA × mB) ℂ ↦
          linearEntanglementEntropy (unitaryConj U ρ))
        (TauCeti.haarProb (Matrix.unitaryGroup (mA × mB) ℂ)) ≤
      2 / ((Fintype.card mA * Fintype.card mB : ℝ) ^ 2) := by
  rw [haarVariance_linearEntanglementEntropy_pureState hρ]; dsimp only
  have hdA : (1 : ℝ) ≤ Fintype.card mA := by exact_mod_cast Fintype.card_pos (α := mA)
  have hdB : (1 : ℝ) ≤ Fintype.card mB := by exact_mod_cast Fintype.card_pos (α := mB)
  have hd : (1 : ℝ) ≤ Fintype.card mA * Fintype.card mB := by nlinarith
  have hnum : 2 * ((Fintype.card mA : ℝ) ^ 2 - 1) * ((Fintype.card mB : ℝ) ^ 2 - 1) ≤
      2 * ((Fintype.card mA : ℝ) * Fintype.card mB) ^ 2 := by
    have ha0 : 0 ≤ (Fintype.card mA : ℝ) ^ 2 - 1 := by nlinarith
    have hb0 : 0 ≤ (Fintype.card mB : ℝ) ^ 2 - 1 := by nlinarith
    nlinarith [sq_nonneg (Fintype.card mA : ℝ), sq_nonneg (Fintype.card mB : ℝ)]
  have hden : ((Fintype.card mA : ℝ) * Fintype.card mB) ^ 4 ≤
      ((Fintype.card mA : ℝ) * Fintype.card mB + 1) ^ 2 *
        ((Fintype.card mA : ℝ) * Fintype.card mB + 2) *
        ((Fintype.card mA : ℝ) * Fintype.card mB + 3) := by
    set d : ℝ := Fintype.card mA * Fintype.card mB
    nlinarith [sq_nonneg d, mul_nonneg (sq_nonneg d) (by linarith : 0 ≤ d)]
  have hdpos : (0 : ℝ) < ((Fintype.card mA : ℝ) * Fintype.card mB) ^ 2 := by positivity
  have hdenpos : (0 : ℝ) < ((Fintype.card mA : ℝ) * Fintype.card mB + 1) ^ 2 *
      ((Fintype.card mA : ℝ) * Fintype.card mB + 2) *
      ((Fintype.card mA : ℝ) * Fintype.card mB + 3) := by positivity
  rw [div_le_div_iff₀ hdenpos hdpos]
  calc
    2 * ((Fintype.card mA : ℝ) ^ 2 - 1) * ((Fintype.card mB : ℝ) ^ 2 - 1) *
        ((Fintype.card mA : ℝ) * Fintype.card mB) ^ 2
        ≤ 2 * ((Fintype.card mA : ℝ) * Fintype.card mB) ^ 4 := by
          nlinarith [mul_le_mul_of_nonneg_right hnum hdpos.le]
    _ ≤ 2 * (((Fintype.card mA : ℝ) * Fintype.card mB + 1) ^ 2 *
          ((Fintype.card mA : ℝ) * Fintype.card mB + 2) *
          ((Fintype.card mA : ℝ) * Fintype.card mB + 3)) :=
        mul_le_mul_of_nonneg_left hden (by norm_num)

/-- Chebyshev typicality of $E_{\mathrm{lin}}$ under Haar measure (Section 2.3):
$\mathbb{P}_U(|E_{\mathrm{lin}}(U\rho U^\dagger) - \mathbb{E}[E_{\mathrm{lin}}]| \ge
\varepsilon) \le \frac{2(d_A^2 - 1)(d_B^2 - 1)}{(d+1)^2(d+2)(d+3)\varepsilon^2}$. -/
theorem haarMeasureReal_abs_linearEntanglementEntropy_sub_ge_le
    {mA mB : Type*} [Fintype mA] [Fintype mB] [DecidableEq mA] [DecidableEq mB]
    [Nonempty mA] [Nonempty mB] {ρ : Matrix (mA × mB) (mA × mB) ℂ} (hρ : IsPureStateMatrix ρ)
    {ε : ℝ} (hε : 0 < ε) :
    (TauCeti.haarProb (Matrix.unitaryGroup (mA × mB) ℂ)).real
        {U : Matrix.unitaryGroup (mA × mB) ℂ |
          ε ≤ |linearEntanglementEntropy (unitaryConj U ρ) -
            (1 - (Fintype.card mA + Fintype.card mB : ℝ) /
              (Fintype.card mA * Fintype.card mB + 1))|} ≤
      let dA : ℝ := Fintype.card mA; let dB : ℝ := Fintype.card mB; let d : ℝ := dA * dB
      2 * (dA ^ 2 - 1) * (dB ^ 2 - 1) / ((d + 1) ^ 2 * (d + 2) * (d + 3) * ε ^ 2) := by
  have hmem := memLp_two_of_continuous (continuous_linearEntanglementEntropy_unitaryConj ρ)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem hε
  rw [haarIntegral_linearEntanglementEntropy_pureState hρ,
    haarVariance_linearEntanglementEntropy_pureState hρ] at hcheb
  dsimp only at hcheb ⊢
  have hnn : 0 ≤ 2 * ((Fintype.card mA : ℝ) ^ 2 - 1) * ((Fintype.card mB : ℝ) ^ 2 - 1) /
      (((Fintype.card mA : ℝ) * Fintype.card mB + 1) ^ 2 *
        ((Fintype.card mA : ℝ) * Fintype.card mB + 2) *
        ((Fintype.card mA : ℝ) * Fintype.card mB + 3)) / ε ^ 2 := by
    have hdA : (1 : ℝ) ≤ Fintype.card mA := by exact_mod_cast Fintype.card_pos (α := mA)
    have hdB : (1 : ℝ) ≤ Fintype.card mB := by exact_mod_cast Fintype.card_pos (α := mB)
    have ha0 : 0 ≤ (Fintype.card mA : ℝ) ^ 2 - 1 := by nlinarith
    have hb0 : 0 ≤ (Fintype.card mB : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hle := ENNReal.toReal_le_of_le_ofReal hnn hcheb
  rw [← Measure.real_def] at hle
  refine hle.trans_eq ?_
  rw [div_div]

/-! ### Part 2: 8-Copy Expectation, Variance $\Delta^2 M_{\mathrm{lin}}$, and Typicality (Eq. 10) -/

private def fin8SplitEquiv (n : ℕ) :
    (Fin 8 → QubitIdx n) ≃ (Fin 4 → QubitIdx n) × (Fin 4 → QubitIdx n) where
  toFun v := (fun i ↦ v ⟨i.1, by omega⟩, fun i ↦ v ⟨i.1 + 4, by omega⟩)
  invFun p i := if hi : i.1 < 4 then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - 4, by omega⟩
  left_inv v := funext fun i ↦ by fin_cases i <;> rfl
  right_inv p := Prod.ext (funext fun i ↦ by fin_cases i <;> rfl)
    (funext fun i ↦ by fin_cases i <;> rfl)

private lemma trace_pauliQ_mul_kroneckerPower_sq (n : ℕ)
    (σ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    ((pauliQ n * σ.kroneckerPower (Fin 4)).trace) ^ 2 =
      ((pauliQ n ⊗ₖ pauliQ n).reindex (fin8SplitEquiv n).symm (fin8SplitEquiv n).symm *
        σ.kroneckerPower (Fin 8)).trace := by
  have hmul :
      ((pauliQ n ⊗ₖ pauliQ n).reindex (fin8SplitEquiv n).symm (fin8SplitEquiv n).symm *
          σ.kroneckerPower (Fin 8)) =
        ((pauliQ n * σ.kroneckerPower (Fin 4)) ⊗ₖ
          (pauliQ n * σ.kroneckerPower (Fin 4))).reindex
          (fin8SplitEquiv n).symm (fin8SplitEquiv n).symm := by
    have hk8 : σ.kroneckerPower (Fin 8) =
        (σ.kroneckerPower (Fin 4) ⊗ₖ σ.kroneckerPower (Fin 4)).reindex
          (fin8SplitEquiv n).symm (fin8SplitEquiv n).symm := by
      ext v u
      simp only [Matrix.kroneckerPower_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, Matrix.kroneckerMap_apply]
      rw [Fin.prod_univ_add (a := 4) (b := 4)]
      congr 1
    rw [hk8]
    have hre : ∀ A B : Matrix ((Fin 4 → QubitIdx n) × (Fin 4 → QubitIdx n))
        ((Fin 4 → QubitIdx n) × (Fin 4 → QubitIdx n)) ℂ,
        A.reindex (fin8SplitEquiv n).symm (fin8SplitEquiv n).symm *
          B.reindex (fin8SplitEquiv n).symm (fin8SplitEquiv n).symm =
        (A * B).reindex (fin8SplitEquiv n).symm (fin8SplitEquiv n).symm := fun A B ↦ by
      ext v u
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.mul_apply]
      exact Equiv.sum_comp (fin8SplitEquiv n)
        (fun j ↦ A (fin8SplitEquiv n v) j * B j (fin8SplitEquiv n u))
    rw [hre, ← Matrix.mul_kronecker_mul]
  rw [hmul]
  have htr : ∀ M : Matrix ((Fin 4 → QubitIdx n) × (Fin 4 → QubitIdx n))
      ((Fin 4 → QubitIdx n) × (Fin 4 → QubitIdx n)) ℂ,
      (M.reindex (fin8SplitEquiv n).symm (fin8SplitEquiv n).symm).trace = M.trace := fun M ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm]
    exact Equiv.sum_comp (fin8SplitEquiv n) (fun p ↦ M p p)
  rw [htr, Matrix.trace_kronecker, sq]

private lemma re_trace_pauliQ_eq_trace {n : ℕ}
    {σ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hσ : σ.IsHermitian) :
    (((pauliQ n * σ.kroneckerPower (Fin 4)).trace.re : ℝ) : ℂ) =
      (pauliQ n * σ.kroneckerPower (Fin 4)).trace := by
  rw [trace_pauliQ_mul_kroneckerPower]
  have hre : ∀ α : PauliLabel n, (pauliString α * σ).trace ^ 4 =
      ((((pauliString α * σ).trace.re) ^ 4 : ℝ) : ℂ) := fun α ↦ by
    rw [trace_pauliString_mul_eq_re_of_isHermitian hσ α]; norm_cast
  simp_rw [hre, ← Complex.ofReal_sum]
  have h4 : ((4 : ℂ) ^ n)⁻¹ = ((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h4, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma trace_pauliQ_kronecker_permOp (n : ℕ) (π : Equiv.Perm (Fin 8)) :
    ((pauliQ n ⊗ₖ pauliQ n).reindex (fin8SplitEquiv n).symm (fin8SplitEquiv n).symm *
        permOp (QubitIdx n) π).trace =
      ((4 : ℂ) ^ n)⁻¹ ^ 2 * ∑ P : PauliLabel n, ∑ P' : PauliLabel n,
        (permOp (QubitIdx n) π * Matrix.piKronecker (fun i : Fin 8 ↦
          if i.1 < 4 then pauliString P else pauliString P')).trace := by
  have hO : (pauliQ n ⊗ₖ pauliQ n).reindex (fin8SplitEquiv n).symm (fin8SplitEquiv n).symm =
      ((4 : ℂ) ^ n)⁻¹ ^ 2 • ∑ P : PauliLabel n, ∑ P' : PauliLabel n,
        Matrix.piKronecker (fun i : Fin 8 ↦ if i.1 < 4 then pauliString P else pauliString P') := by
    rw [pauliQ_def, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, ← sq]
    ext v u
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P' _ ↦ ?_
    simp only [Matrix.piKronecker_apply, Matrix.kroneckerPower_apply]
    rw [Fin.prod_univ_add (a := 4) (b := 4)]
    congr 1
  rw [hO, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum]
  congr 1; refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Matrix.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun P' _ ↦ Matrix.trace_mul_comm _ _

/-- **Repaired 8-copy expectation** (Appendix D, line 1620, restoring missing $1/d^2$):
$\mathbb{E}_U[\mathrm{Tr}(Q (U\rho U^\dagger)^{\otimes 4})^2] =
\frac{16(d^2 + 15d + 68)}{d^2 (d+3)(d+5)(d+6)(d+7)}$ where $d = 2^n$. -/
theorem haarIntegral_trace_pauliQ_mul_pauliQ (n : ℕ)
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    (∫ U : Matrix.unitaryGroup (QubitIdx n) ℂ,
      ((pauliQ n * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace.re) ^ 2
        ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) =
      let d : ℝ := (2 : ℝ) ^ n
      16 * (d ^ 2 + 15 * d + 68) / (d ^ 2 * (d + 3) * (d + 5) * (d + 6) * (d + 7)) := by
  let O := (pauliQ n ⊗ₖ pauliQ n).reindex (fin8SplitEquiv n).symm (fin8SplitEquiv n).symm
  refine haarIntegral_re_of_trace_kroneckerPower 8 O hρ _ (fun U ↦ ?_) ?_
  · rw [Complex.ofReal_pow, re_trace_pauliQ_eq_trace (hρ.unitaryConj U).1,
      trace_pauliQ_mul_kroneckerPower_sq]
  · dsimp only [O]
    simp_rw [trace_pauliQ_kronecker_permOp, ← Finset.mul_sum, sum_trace_permOp_mul_pauliQ_pair]
    simp only [Finset.prod_range_succ, card_qubitIdx, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_zero, add_zero, Nat.cast_one]
    have hd : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have h4 : (4 : ℂ) ^ n = ((2 : ℂ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hpos : ∀ k : ℕ, (2 : ℂ) ^ n + (k : ℂ) ≠ 0 := fun k ↦ by
      exact_mod_cast (show 2 ^ n + k ≠ 0 by positivity)
    have h1 : (2 : ℂ) ^ n + 1 ≠ 0 := by simpa using hpos 1
    have h2 : (2 : ℂ) ^ n + 2 ≠ 0 := by simpa using hpos 2
    have h3 : (2 : ℂ) ^ n + 3 ≠ 0 := by simpa using hpos 3
    have h4p : (2 : ℂ) ^ n + 4 ≠ 0 := by simpa using hpos 4
    have h5 : (2 : ℂ) ^ n + 5 ≠ 0 := by simpa using hpos 5
    have h6 : (2 : ℂ) ^ n + 6 ≠ 0 := by simpa using hpos 6
    have h7 : (2 : ℂ) ^ n + 7 ≠ 0 := by simpa using hpos 7
    push_cast; rw [h4]; field_simp [hd, h1, h2, h3, h4p, h5, h6, h7]; ring

/-- Equivalent Kronecker-product form of the repaired 8-copy expectation
$\mathbb{E}_U[\mathrm{Re}\,\mathrm{Tr}((Q \otimes Q)(U \rho U^\dagger)^{\otimes 8})]$. -/
theorem haarIntegral_trace_kronecker_pauliQ_pureState (n : ℕ)
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    (∫ U : Matrix.unitaryGroup (QubitIdx n) ℂ,
      ((pauliQ n ⊗ₖ pauliQ n) *
        ((unitaryConj U ρ).kroneckerPower (Fin 4) ⊗ₖ
          (unitaryConj U ρ).kroneckerPower (Fin 4))).trace.re
        ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) =
      let d : ℝ := (2 : ℝ) ^ n
      16 * (d ^ 2 + 15 * d + 68) / (d ^ 2 * (d + 3) * (d + 5) * (d + 6) * (d + 7)) := by
  have heq : (fun U : Matrix.unitaryGroup (QubitIdx n) ℂ ↦
      ((pauliQ n ⊗ₖ pauliQ n) *
        ((unitaryConj U ρ).kroneckerPower (Fin 4) ⊗ₖ
          (unitaryConj U ρ).kroneckerPower (Fin 4))).trace.re) =
      fun U ↦ ((pauliQ n * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace.re) ^ 2 := by
    funext U
    conv_lhs =>
      rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
        ← re_trace_pauliQ_eq_trace (hρ.unitaryConj U).1, ← Complex.ofReal_mul, Complex.ofReal_re,
        ← sq]
  rw [heq, haarIntegral_trace_pauliQ_mul_pauliQ n hρ]

private lemma continuous_stabilizerPurity_unitaryConj (n : ℕ)
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    Continuous (fun U : Matrix.unitaryGroup (QubitIdx n) ℂ ↦
      stabilizerPurity (unitaryConj U ρ)) := by
  have hU : Continuous (fun U : Matrix.unitaryGroup (QubitIdx n) ℂ ↦ unitaryConj U ρ) := by
    simpa only [unitaryConj_def] using Matrix.continuous_unitaryGroup_conj ρ
  simp_rw [stabilizerPurity_def]
  exact continuous_const.mul
    (Complex.continuous_re.comp
      ((continuous_const.mul (continuous_kroneckerPower hU 4)).matrix_trace))

/-- **Variance of linear stabilizer entropy** (Section 2.3 Eq. 10 & Appendix D Eq. 66):
$\Delta^2 M_{\mathrm{lin}} = \frac{96(d - 1)}{(d + 3)^2 (d + 5)(d + 6)(d + 7)}$
where $d = 2^n$. -/
theorem haarVariance_linearStabilizerEntropy_pureState (n : ℕ)
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    ProbabilityTheory.variance
        (fun U : Matrix.unitaryGroup (QubitIdx n) ℂ ↦
          linearStabilizerEntropy (unitaryConj U ρ))
        (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) =
      let d : ℝ := (2 : ℝ) ^ n
      96 * (d - 1) / ((d + 3) ^ 2 * (d + 5) * (d + 6) * (d + 7)) := by
  have hc := continuous_stabilizerPurity_unitaryConj n ρ
  have hvar :
      ProbabilityTheory.variance
          (fun U : Matrix.unitaryGroup (QubitIdx n) ℂ ↦
            linearStabilizerEntropy (unitaryConj U ρ))
          (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) =
        ProbabilityTheory.variance
          (fun U : Matrix.unitaryGroup (QubitIdx n) ℂ ↦
            stabilizerPurity (unitaryConj U ρ))
          (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) := by
    simp_rw [linearStabilizerEntropy_def]
    exact ProbabilityTheory.variance_const_sub hc.aestronglyMeasurable 1
  rw [hvar, ProbabilityTheory.variance_eq_sub (memLp_two_of_continuous hc)]
  change (∫ U, stabilizerPurity (unitaryConj U ρ) ^ 2 ∂_) -
      (∫ U, stabilizerPurity (unitaryConj U ρ) ∂_) ^ 2 = _
  simp_rw [stabilizerPurity_def, mul_pow]
  rw [MeasureTheory.integral_const_mul, haarIntegral_trace_pauliQ_mul_pauliQ n hρ]
  have hm := haarIntegral_stabilizerPurity_pureState n hρ
  simp_rw [stabilizerPurity_def] at hm
  rw [hm]
  dsimp only
  have hd : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpos : ∀ k : ℕ, (2 : ℝ) ^ n + (k : ℝ) ≠ 0 := fun k ↦ by positivity
  have h3 := hpos 3; have h5 := hpos 5; have h6 := hpos 6; have h7 := hpos 7
  field_simp [hd, h3, h5, h6, h7]; ring

/-- Upper bound $\Delta^2 M_{\mathrm{lin}} \le \frac{96}{d^4}$ ($O(1/d^4)$, Eq. 10 / App. D). -/
theorem haarVariance_linearStabilizerEntropy_le (n : ℕ)
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    ProbabilityTheory.variance
        (fun U : Matrix.unitaryGroup (QubitIdx n) ℂ ↦
          linearStabilizerEntropy (unitaryConj U ρ))
        (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) ≤
      96 / ((2 : ℝ) ^ n) ^ 4 := by
  rw [haarVariance_linearStabilizerEntropy_pureState n hρ]; dsimp only
  set d : ℝ := (2 : ℝ) ^ n
  have hd1 : 1 ≤ d := one_le_pow₀ (by norm_num)
  have hdpos : 0 < d ^ 4 := by positivity
  have hdenpos : 0 < (d + 3) ^ 2 * (d + 5) * (d + 6) * (d + 7) := by positivity
  rw [div_le_div_iff₀ hdenpos hdpos]
  have h1 : 96 * (d - 1) * d ^ 4 ≤ 96 * d ^ 5 := by nlinarith
  have h2 : d ^ 5 ≤ (d + 3) ^ 2 * (d + 5) * (d + 6) * (d + 7) := by
    nlinarith [sq_nonneg d, pow_nonneg (by positivity : 0 ≤ d) 3,
      pow_nonneg (by positivity : 0 ≤ d) 4]
  nlinarith

/-- Chebyshev typicality of $M_{\mathrm{lin}}$ under Haar measure (Section 2.3):
$\mathbb{P}_U(|M_{\mathrm{lin}}(U\rho U^\dagger) - \mathbb{E}[M_{\mathrm{lin}}]| \ge
\varepsilon) \le \frac{96(d - 1)}{(d+3)^2(d+5)(d+6)(d+7)\varepsilon^2}$. -/
theorem haarMeasureReal_abs_linearStabilizerEntropy_sub_ge_le (n : ℕ)
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ)
    {ε : ℝ} (hε : 0 < ε) :
    (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)).real
        {U : Matrix.unitaryGroup (QubitIdx n) ℂ |
          ε ≤ |linearStabilizerEntropy (unitaryConj U ρ) -
            (1 - 4 / ((2 : ℝ) ^ n + 3))|} ≤
      let d : ℝ := (2 : ℝ) ^ n
      96 * (d - 1) / ((d + 3) ^ 2 * (d + 5) * (d + 6) * (d + 7) * ε ^ 2) := by
  have hc : Continuous (fun U : Matrix.unitaryGroup (QubitIdx n) ℂ ↦
      linearStabilizerEntropy (unitaryConj U ρ)) := by
    simp_rw [linearStabilizerEntropy_def]
    exact continuous_const.sub (continuous_stabilizerPurity_unitaryConj n ρ)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (memLp_two_of_continuous hc) hε
  rw [haarIntegral_linearStabilizerEntropy_pureState n hρ,
    haarVariance_linearStabilizerEntropy_pureState n hρ] at hcheb
  dsimp only at hcheb ⊢
  have hd1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hnn : 0 ≤ 96 * ((2 : ℝ) ^ n - 1) /
      (((2 : ℝ) ^ n + 3) ^ 2 * ((2 : ℝ) ^ n + 5) * ((2 : ℝ) ^ n + 6) *
        ((2 : ℝ) ^ n + 7)) / ε ^ 2 := by
    have h0 : 0 ≤ (2 : ℝ) ^ n - 1 := sub_nonneg.mpr hd1
    positivity
  have hle := ENNReal.toReal_le_of_le_ofReal hnn hcheb
  rw [← Measure.real_def] at hle
  exact hle.trans_eq (div_div _ _ _)

/-! ### Part 3: Golden State, Jensen Bound, and Sharp $n \ge 5$ Thresholds (Eqs. 12–14) -/

private noncomputable def goldenSingleQubit : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) •
    (singlePauli 1 + singlePauli 2 + singlePauli 3))

/-- The single-qubit golden state density matrix (Section 3, Eq. 12):
$|G\rangle\langle G| = \frac{1}{2}\!\left(I_2 + \frac{X + Y + Z}{\sqrt{3}}\right)$. -/
@[nolint defsWithUnderscore]
noncomputable def goldenStateMatrix : Matrix (QubitIdx 1) (QubitIdx 1) ℂ :=
  (1 / 2 : ℂ) • (1 + ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) •
    (pauliString (fun _ ↦ 1) + pauliString (fun _ ↦ 2) + pauliString (fun _ ↦ 3)))

/-- Definitional unfolding of `goldenStateMatrix`. -/
lemma goldenStateMatrix_def :
    goldenStateMatrix =
      (1 / 2 : ℂ) • (1 + ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) •
        (pauliString (fun _ ↦ 1) + pauliString (fun _ ↦ 2) + pauliString (fun _ ↦ 3))) := by
  rfl

/-- The $n$-qubit golden product state $|G\rangle\langle G|^{\otimes n}$
(Section 3, Eqs. 13–14). -/
@[nolint defsWithUnderscore]
noncomputable def goldenStateProductMatrix (n : ℕ) : Matrix (QubitIdx n) (QubitIdx n) ℂ :=
  qubitTensorProd (fun _ : Fin n ↦
    (1 / 2 : ℂ) • (1 + ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) •
      (singlePauli 1 + singlePauli 2 + singlePauli 3)))

/-- Definitional unfolding of `goldenStateProductMatrix`. -/
lemma goldenStateProductMatrix_def (n : ℕ) :
    goldenStateProductMatrix n =
      qubitTensorProd (fun _ : Fin n ↦
        (1 / 2 : ℂ) • (1 + ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) •
          (singlePauli 1 + singlePauli 2 + singlePauli 3))) := by
  rfl

private lemma goldenStateProductMatrix_eq_qubitTensorProd (n : ℕ) :
    goldenStateProductMatrix n = qubitTensorProd (fun _ : Fin n ↦ goldenSingleQubit) :=
  rfl

/-- The single-qubit golden state coincides with the $n = 1$ golden product state. -/
theorem goldenStateMatrix_eq_goldenStateProductMatrix_one :
    goldenStateMatrix = goldenStateProductMatrix 1 := by
  ext x y
  simp only [goldenStateMatrix_def, goldenStateProductMatrix_def, Matrix.smul_apply,
    Matrix.add_apply, Matrix.one_apply, smul_eq_mul, pauliString_apply, qubitTensorProd_apply,
    Fin.prod_univ_one]
  have hx : (x = y) ↔ (x 0 = y 0) :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  simp [hx]

private lemma goldenSingleQubit_isHermitian : goldenSingleQubit.IsHermitian := by
  rw [Matrix.IsHermitian, goldenSingleQubit, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_add, singlePauli_conjTranspose,
    singlePauli_conjTranspose, singlePauli_conjTranspose]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [one_div, star_inv₀, star_ofNat]
  have hinv : star ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) := by simp
  rw [hhalf, hinv]

private lemma sum_pauli123_mul_self :
    (singlePauli 1 + singlePauli 2 + singlePauli 3) *
      (singlePauli 1 + singlePauli 2 + singlePauli 3) =
    (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rcases singlePauli_mul_offDiag with ⟨h12, h21, h13, h31, h23, h32⟩
  have hexp :
      (singlePauli 1 + singlePauli 2 + singlePauli 3) *
        (singlePauli 1 + singlePauli 2 + singlePauli 3) =
      (singlePauli 1 * singlePauli 1 + singlePauli 2 * singlePauli 2 +
        singlePauli 3 * singlePauli 3) +
      (singlePauli 1 * singlePauli 2 + singlePauli 2 * singlePauli 1) +
      (singlePauli 1 * singlePauli 3 + singlePauli 3 * singlePauli 1) +
      (singlePauli 2 * singlePauli 3 + singlePauli 3 * singlePauli 2) := by
    noncomm_ring
  rw [hexp, singlePauli_mul_self, singlePauli_mul_self, singlePauli_mul_self,
    h12, h21, h13, h31, h23, h32]
  have h0a : Complex.I • singlePauli 3 + (-Complex.I) • singlePauli 3 = 0 := by
    rw [neg_smul, add_neg_cancel]
  have h0b : (-Complex.I) • singlePauli 2 + Complex.I • singlePauli 2 = 0 := by
    rw [neg_smul, neg_add_cancel]
  have h0c : Complex.I • singlePauli 1 + (-Complex.I) • singlePauli 1 = 0 := by
    rw [neg_smul, add_neg_cancel]
  rw [h0a, h0b, h0c, add_zero, add_zero, add_zero]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs <;> ring

private lemma goldenSingleQubit_mul_self :
    goldenSingleQubit * goldenSingleQubit = goldenSingleQubit := by
  set c : ℂ := ((Real.sqrt 3 : ℝ)⁻¹ : ℂ)
  set S : Matrix (Fin 2) (Fin 2) ℂ := singlePauli 1 + singlePauli 2 + singlePauli 3
  have hc2 : c * c = (1 / 3 : ℂ) := by
    have hr : (Real.sqrt 3 : ℝ)⁻¹ * (Real.sqrt 3 : ℝ)⁻¹ = 1 / 3 := by
      rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    dsimp [c]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hr]
    norm_num
  have h1c : (1 + c • S) * (1 + c • S) = (2 : ℂ) • (1 + c • S) := by
    calc
      (1 + c • S) * (1 + c • S)
          = 1 + (c • S + c • S) + (c * c) • (S * S) := by
            simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul]
            abel
      _ = 1 + (2 * c) • S + ((1 / 3 : ℂ) * 3) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [sum_pauli123_mul_self, hc2, smul_smul, ← add_smul, two_mul]
      _ = (2 : ℂ) • (1 + c • S) := by
            have h1 : ((1 / 3 : ℂ) * 3) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by norm_num
            have h2 : (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 + 1 := by
              rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
            rw [h1]
            conv_rhs => rw [smul_add, smul_smul, h2]
            abel
  rw [goldenSingleQubit, Matrix.smul_mul, Matrix.mul_smul]
  change (1 / 2 : ℂ) • ((1 / 2 : ℂ) • ((1 + c • S) * (1 + c • S))) =
    (1 / 2 : ℂ) • (1 + c • S)
  rw [h1c, smul_smul, smul_smul]
  congr 1
  norm_num

private lemma goldenSingleQubit_trace : goldenSingleQubit.trace = 1 := by
  rw [goldenSingleQubit, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
    Fintype.card_fin, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add,
    singlePauli_trace, singlePauli_trace, singlePauli_trace]
  norm_num

private lemma trace_singlePauli_mul_goldenSingleQubit (a : Fin 4) :
    (singlePauli a * goldenSingleQubit).trace =
      if a = 0 then (1 : ℂ) else ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) := by
  rw [goldenSingleQubit, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add,
    Matrix.mul_one, singlePauli_trace, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add,
    Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, singlePauli_trace_mul,
    singlePauli_trace_mul, singlePauli_trace_mul, smul_eq_mul, smul_eq_mul]
  fin_cases a <;> norm_num <;> ring

private lemma trace_singlePauli_mul_goldenSingleQubit_re_pow_four (a : Fin 4) :
    ((singlePauli a * goldenSingleQubit).trace.re) ^ 4 =
      if a = 0 then (1 : ℝ) else 1 / 9 := by
  rw [trace_singlePauli_mul_goldenSingleQubit]
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte, ← Complex.ofReal_inv, Complex.ofReal_re]
    have hsq : (Real.sqrt 3 : ℝ)⁻¹ ^ 2 = 1 / 3 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [show (Real.sqrt 3 : ℝ)⁻¹ ^ 4 = ((Real.sqrt 3 : ℝ)⁻¹ ^ 2) ^ 2 by ring, hsq]
    norm_num

/-- Every $n$-qubit golden product state `goldenStateProductMatrix n` is a pure state density
matrix. -/
theorem isPureStateMatrix_goldenStateProductMatrix (n : ℕ) :
    IsPureStateMatrix (goldenStateProductMatrix n) := by
  rw [isPureStateMatrix_iff, goldenStateProductMatrix_eq_qubitTensorProd]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, qubitTensorProd_conjTranspose]
    congr 1; funext _; exact goldenSingleQubit_isHermitian.eq
  · rw [qubitTensorProd_mul]
    congr 1; funext _; exact goldenSingleQubit_mul_self
  · rw [qubitTensorProd_trace, goldenSingleQubit_trace, Finset.prod_const_one]

/-- The single-qubit golden state `goldenStateMatrix` is a pure state density matrix. -/
theorem isPureStateMatrix_goldenStateMatrix :
    IsPureStateMatrix goldenStateMatrix := by
  rw [goldenStateMatrix_eq_goldenStateProductMatrix_one]
  exact isPureStateMatrix_goldenStateProductMatrix 1

/-- Stabilizer purity of the $n$-qubit golden product state:
$\mathrm{SP}(|G\rangle\langle G|^{\otimes n}) = \left(\frac{2}{3}\right)^n$. -/
theorem stabilizerPurity_goldenStateProductMatrix (n : ℕ) :
    stabilizerPurity (goldenStateProductMatrix n) = (2 / 3 : ℝ) ^ n := by
  rw [stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian
    (isPureStateMatrix_goldenStateProductMatrix n).1]
  have hfac (α : PauliLabel n) :
      ((pauliString α * goldenStateProductMatrix n).trace.re) ^ 4 =
        ∏ i : Fin n, if α i = 0 then (1 : ℝ) else 1 / 9 := by
    have htr : (pauliString α * goldenStateProductMatrix n).trace =
        ((∏ i : Fin n, (singlePauli (α i) * goldenSingleQubit).trace.re : ℝ) : ℂ) := by
      rw [pauliString_def, goldenStateProductMatrix_eq_qubitTensorProd, qubitTensorProd_mul,
        qubitTensorProd_trace, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [trace_singlePauli_mul_goldenSingleQubit]
      by_cases hi : α i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [htr, Complex.ofReal_re, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦
      trace_singlePauli_mul_goldenSingleQubit_re_pow_four (α i)
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Fin 4) ↦ if a = 0 then (1 : ℝ) else 1 / 9)]
  have h1 : (∑ a : Fin 4, if a = 0 then (1 : ℝ) else 1 / 9) = 4 / 3 := by
    rw [Fin.sum_univ_four]; norm_num
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← div_pow]
  norm_num

/-- Linear stabilizer entropy of the $n$-qubit golden product state (Section 3, Eq. 14):
$M_{\mathrm{lin}}(|G\rangle\langle G|^{\otimes n}) = 1 - \left(\frac{2}{3}\right)^n$. -/
theorem linearStabilizerEntropy_goldenStateProductMatrix (n : ℕ) :
    linearStabilizerEntropy (goldenStateProductMatrix n) = 1 - (2 / 3 : ℝ) ^ n := by
  rw [linearStabilizerEntropy_def, stabilizerPurity_goldenStateProductMatrix]

/-- 2-stabilizer Rényi entropy of the $n$-qubit golden product state (Section 3, Eq. 13):
$M_2(|G\rangle\langle G|^{\otimes n}) = n \log \frac{3}{2}$. -/
theorem stabilizerRenyi2_goldenStateProductMatrix (n : ℕ) :
    stabilizerRenyi2 (goldenStateProductMatrix n) = (n : ℝ) * Real.log (3 / 2) := by
  rw [stabilizerRenyi2_def, stabilizerPurity_goldenStateProductMatrix, Real.log_pow,
    show -((n : ℝ) * Real.log (2 / 3)) = (n : ℝ) * (-Real.log (2 / 3)) by ring,
    ← Real.log_inv, inv_div]

/-- Stabilizer purity of the single-qubit golden state: $\mathrm{SP}(|G\rangle\langle G|) = 2/3$. -/
theorem stabilizerPurity_goldenStateMatrix :
    stabilizerPurity goldenStateMatrix = 2 / 3 := by
  rw [goldenStateMatrix_eq_goldenStateProductMatrix_one,
    stabilizerPurity_goldenStateProductMatrix, pow_one]

/-- Linear stabilizer entropy of the single-qubit golden state:
$M_{\mathrm{lin}}(|G\rangle\langle G|) = 1/3$. -/
theorem linearStabilizerEntropy_goldenStateMatrix :
    linearStabilizerEntropy goldenStateMatrix = 1 / 3 := by
  rw [linearStabilizerEntropy_def, stabilizerPurity_goldenStateMatrix]; norm_num

/-- 2-stabilizer Rényi entropy of the single-qubit golden state:
$M_2(|G\rangle\langle G|) = \log \frac{3}{2}$. -/
theorem stabilizerRenyi2_goldenStateMatrix :
    stabilizerRenyi2 goldenStateMatrix = Real.log (3 / 2) := by
  rw [goldenStateMatrix_eq_goldenStateProductMatrix_one,
    stabilizerRenyi2_goldenStateProductMatrix, Nat.cast_one, one_mul]

/-- Single-qubit stabilizer purity lower bound: for any pure single-qubit state $\rho$,
$\frac{2}{3} \le \mathrm{SP}(\rho)$. -/
theorem stabilizerPurity_ge_goldenState_of_pure
    {ρ : Matrix (QubitIdx 1) (QubitIdx 1) ℂ} (hρ : IsPureStateMatrix ρ) :
    2 / 3 ≤ stabilizerPurity ρ := by
  let t : Fin 4 → ℝ := fun a ↦ (pauliString (fun _ : Fin 1 ↦ a) * ρ).trace.re
  have hsum_eq : ∀ f : PauliLabel 1 → ℝ,
      (∑ α : PauliLabel 1, f α) = ∑ a : Fin 4, f (fun _ ↦ a) := fun f ↦
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) f (fun a ↦ f (fun _ ↦ a))
      fun α ↦ by congr 1; funext i; fin_cases i; rfl
  have ht0 : t 0 = 1 := by
    have hz : (fun _ : Fin 1 ↦ (0 : Fin 4)) = (0 : PauliLabel 1) := rfl
    simp [t, hz, pauliString_zero, hρ.2.2]
  have htom := hρ.sum_pauliTomography_eq_one
  simp only [pauliTomography_def, ← Finset.sum_div, pow_one, hsum_eq] at htom
  have hsq_sum : t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2 = 2 := by
    have h2 : ∑ a : Fin 4, t a ^ 2 = 2 := by linarith
    simpa [Fin.sum_univ_four] using h2
  have hxyz : t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2 = 1 := by rw [ht0] at hsq_sum; linarith
  have hcs : (t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2) ^ 2 ≤ 3 * (t 1 ^ 4 + t 2 ^ 4 + t 3 ^ 4) := by
    nlinarith [sq_nonneg (t 1 ^ 2 - t 2 ^ 2), sq_nonneg (t 2 ^ 2 - t 3 ^ 2),
      sq_nonneg (t 3 ^ 2 - t 1 ^ 2)]
  have h4 : 1 / 3 ≤ t 1 ^ 4 + t 2 ^ 4 + t 3 ^ 4 := by rw [hxyz] at hcs; linarith
  rw [stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian hρ.1, pow_one, hsum_eq,
    Fin.sum_univ_four]
  change (t 0 ^ 4 + t 1 ^ 4 + t 2 ^ 4 + t 3 ^ 4) / 2 ≥ 2 / 3
  rw [ht0]; linarith

/-- Single-qubit optimality of `goldenStateMatrix` for $M_{\mathrm{lin}}$ (Section 3):
for every pure single-qubit state $\rho$, $M_{\mathrm{lin}}(\rho) \le 1/3 =
M_{\mathrm{lin}}(|G\rangle\langle G|)$. -/
theorem linearStabilizerEntropy_le_goldenState_of_pure
    {ρ : Matrix (QubitIdx 1) (QubitIdx 1) ℂ} (hρ : IsPureStateMatrix ρ) :
    linearStabilizerEntropy ρ ≤ 1 / 3 := by
  rw [linearStabilizerEntropy_def]
  linarith [stabilizerPurity_ge_goldenState_of_pure hρ]

/-- Single-qubit optimality of `goldenStateMatrix` for $M_2$ (Section 3):
for every pure single-qubit state $\rho$, $M_2(\rho) \le \log \frac{3}{2} =
M_2(|G\rangle\langle G|)$. -/
theorem stabilizerRenyi2_le_goldenState_of_pure
    {ρ : Matrix (QubitIdx 1) (QubitIdx 1) ℂ} (hρ : IsPureStateMatrix ρ) :
    stabilizerRenyi2 ρ ≤ Real.log (3 / 2) := by
  rw [stabilizerRenyi2_def, show Real.log (3 / 2) = -Real.log (2 / 3) by
    rw [← Real.log_inv, inv_div], neg_le_neg_iff]
  exact Real.log_le_log (by norm_num) (stabilizerPurity_ge_goldenState_of_pure hρ)

/-- **Jensen lower bound on Haar-average 2-stabilizer Rényi entropy** (Section 3, Eq. 13):
$\log \frac{2^n + 3}{4} \le \mathbb{E}_U[M_2(U \rho U^\dagger)]$ for every $n$-qubit pure state
$\rho$. -/
theorem haarIntegral_stabilizerRenyi2_ge (n : ℕ)
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    Real.log (((2 : ℝ) ^ n + 3) / 4) ≤
      ∫ U : Matrix.unitaryGroup (QubitIdx n) ℂ,
        stabilizerRenyi2 (unitaryConj U ρ)
          ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ) := by
  let f : Matrix.unitaryGroup (QubitIdx n) ℂ → ℝ := fun U ↦ stabilizerPurity (unitaryConj U ρ)
  let s : Set ℝ := Set.Ici (((2 : ℝ) ^ n)⁻¹)
  have hs_sub : s ⊆ Set.Ioi 0 :=
    Set.Ici_subset_Ioi.mpr (inv_pos.mpr (pow_pos (by norm_num) n))
  have hconc : ConcaveOn ℝ s Real.log :=
    strictConcaveOn_log_Ioi.concaveOn.subset hs_sub (convex_Ici _)
  have hcont_on : ContinuousOn Real.log s :=
    Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (hs_sub hx)
  have hf_cont : Continuous f := continuous_stabilizerPurity_unitaryConj n ρ
  have hf_mem : ∀ᵐ U ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ), f U ∈ s :=
    Filter.Eventually.of_forall fun U ↦ (hρ.unitaryConj U).inv_two_pow_le_stabilizerPurity
  have hf_int : Integrable f (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) :=
    TauCeti.integrable_continuousMap _ ⟨f, hf_cont⟩
  have hlog_int : Integrable (Real.log ∘ f)
      (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) :=
    TauCeti.integrable_continuousMap _
      ⟨Real.log ∘ f, hf_cont.log fun U ↦ (hρ.unitaryConj U).stabilizerPurity_pos.ne'⟩
  have hjensen := hconc.le_map_integral hcont_on isClosed_Ici hf_mem hf_int hlog_int
  rw [haarIntegral_stabilizerPurity_pureState n hρ] at hjensen
  have heq :
      (∫ U : Matrix.unitaryGroup (QubitIdx n) ℂ,
        stabilizerRenyi2 (unitaryConj U ρ)
          ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) =
      -(∫ U : Matrix.unitaryGroup (QubitIdx n) ℂ,
        Real.log (f U) ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) := by
    simp_rw [stabilizerRenyi2_def]
    exact integral_neg _
  rw [heq, show Real.log (((2 : ℝ) ^ n + 3) / 4) = -Real.log (4 / ((2 : ℝ) ^ n + 3)) by
    rw [← Real.log_inv, inv_div]]
  exact neg_le_neg hjensen

private lemma four_mul_three_pow_lt_iff (n : ℕ) :
    4 * 3 ^ n < 2 ^ n * (2 ^ n + 3) ↔ 5 ≤ n := by
  constructor
  · intro h
    by_contra! hlt
    interval_cases n <;> norm_num at h
  · intro hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h2 : 3 ≤ 2 ^ k := by
        calc 3 ≤ 2 ^ 5 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      rw [pow_succ, pow_succ]
      nlinarith

/-- Sharp $n \ge 5$ threshold for Section 3 Eq. (13):
$n \log \frac{3}{2} < \log \frac{2^n + 3}{4} \iff 5 \le n$
(false for $n \in \{0, 1, 2, 3, 4\}$). -/
theorem goldenStateProduct_renyi2_lt_haarLower_iff (n : ℕ) :
    (n : ℝ) * Real.log (3 / 2) < Real.log (((2 : ℝ) ^ n + 3) / 4) ↔ 5 ≤ n := by
  rw [← Real.log_pow, Real.log_lt_log_iff (by positivity) (by positivity)]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_pow, div_lt_div_iff₀ h2pos (by norm_num), mul_comm _ 4, mul_comm _ ((2 : ℝ) ^ n)]
  exact_mod_cast four_mul_three_pow_lt_iff n

/-- Sharp $n \ge 5$ strict threshold for Section 3 Eq. (14):
$1 - \left(\frac{2}{3}\right)^n < 1 - \frac{4}{2^n + 3} \iff 5 \le n$. -/
theorem goldenStateProduct_linearSE_lt_haarMean_iff (n : ℕ) :
    1 - (2 / 3 : ℝ) ^ n < 1 - 4 / ((2 : ℝ) ^ n + 3) ↔ 5 ≤ n := by
  rw [sub_lt_sub_iff_left, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast four_mul_three_pow_lt_iff n

/-- Sharp $n \ge 5$ non-strict threshold for Section 3 Eq. (14) on $n \ge 1$ qubits:
$1 - \left(\frac{2}{3}\right)^n \le 1 - \frac{4}{2^n + 3} \iff 5 \le n$
(false for $n \in \{1, 2, 3, 4\}$, while equality $0 \le 0$ holds at $n = 0$). -/
theorem goldenStateProduct_linearSE_le_haarMean_iff {n : ℕ} (hn : 1 ≤ n) :
    1 - (2 / 3 : ℝ) ^ n ≤ 1 - 4 / ((2 : ℝ) ^ n + 3) ↔ 5 ≤ n := by
  constructor
  · intro h
    by_contra! hlt
    rw [sub_le_sub_iff_left, div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at h
    have hnat : 4 * 3 ^ n ≤ 2 ^ n * (2 ^ n + 3) := by exact_mod_cast h
    interval_cases n <;> omega
  · intro h5
    exact (goldenStateProduct_linearSE_lt_haarMean_iff n |>.mpr h5).le

/-- Section 3 Eq. (13) for $n \ge 5$:
$M_2(|G\rangle\langle G|^{\otimes n}) < \mathbb{E}_U[M_2(U \rho U^\dagger)]$ for every $n$-qubit
pure state $\rho$. -/
theorem goldenStateProduct_renyi2_lt_haarIntegral_stabilizerRenyi2 {n : ℕ} (hn : 5 ≤ n)
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    stabilizerRenyi2 (goldenStateProductMatrix n) <
      ∫ U : Matrix.unitaryGroup (QubitIdx n) ℂ,
        stabilizerRenyi2 (unitaryConj U ρ)
          ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ) := by
  rw [stabilizerRenyi2_goldenStateProductMatrix]
  exact lt_of_lt_of_le (goldenStateProduct_renyi2_lt_haarLower_iff n |>.mpr hn)
    (haarIntegral_stabilizerRenyi2_ge n hρ)

/-- Section 3 Eq. (14) for $n \ge 5$:
$M_{\mathrm{lin}}(|G\rangle\langle G|^{\otimes n}) <
\mathbb{E}_U[M_{\mathrm{lin}}(U \rho U^\dagger)]$
for every $n$-qubit pure state $\rho$. -/
theorem goldenStateProduct_linearSE_lt_haarIntegral_linearSE {n : ℕ} (hn : 5 ≤ n)
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    linearStabilizerEntropy (goldenStateProductMatrix n) <
      ∫ U : Matrix.unitaryGroup (QubitIdx n) ℂ,
        linearStabilizerEntropy (unitaryConj U ρ)
          ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ) := by
  rw [linearStabilizerEntropy_goldenStateProductMatrix,
    haarIntegral_linearStabilizerEntropy_pureState n hρ]
  exact (goldenStateProduct_linearSE_lt_haarMean_iff n).mpr hn

end Papers.arxiv_2501_19261
