module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pau Colomer, Christian Deppe, Holger Boche,
   Andreas Winter, "Quantum Hypothesis Testing Lemma for Deterministic Identification over
   Quantum Channels", arXiv:2504.20991 (v2), https://arxiv.org/abs/2504.20991v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20991.Preliminaries
public import PaperLib.LinearAlgebra.TraceNorm.DaySo

/-!
# Quantum Hypothesis Testing Lemma and DI Code Construction from Output Packings

This module formalizes Section III (Lemma III.1) and Section IV, Theorem IV.1 of *Quantum
Hypothesis Testing Lemma for Deterministic
Identification over Quantum Channels* (`arXiv:2504.20991v2`), all proved under standard Lean axioms:

1. **Trace norm, Helstrom optimal projector, and Equation (4)**:
   using the canonical `Matrix.traceNorm` (`PaperLib.LinearAlgebra.TraceNorm.DaySo`), the
   Helstrom projector `helstromProjector` onto the nonnegative eigenspaces of a Hermitian difference
   $\rho - \sigma$, the exact Jordan trace-norm identity
   $1 - \frac{1}{2} \|\rho - \sigma\|_1 = \mathrm{Tr}(\rho(\mathbf{1} - S)) +
   \mathrm{Tr}(\sigma S)$,
   and the individual error bounds `re_trace_mul_one_sub_helstromProjector_le` and
   `re_trace_mul_helstromProjector_le`.
2. **Pinching inequality, Equation (5)**:
   for any quantum effect $\Pi$ ($0 \le \Pi \le \mathbf{1}$, i.e.,
   `Π.PosSemidef ∧ (1 - Π).PosSemidef`) and orthogonal projector $S$ ($S^2 = S = S^H$),
   $\Pi \le 2 S \Pi S + 2 (\mathbf{1} - S) \Pi (\mathbf{1} - S) \le
   2 S + 2 (\mathbf{1} - S) \Pi (\mathbf{1} - S)$
   (`pinching_posSemidef_le` and `pinching_effect_le`).
3. **Quantum Hypothesis Testing Lemma (Lemma III.1)**:
   for $0 < \delta \le \sqrt{n} \log_2 |B|$ and $x^n, {x'}^n \in \mathcal{X}^n$ with
   $1 - \frac{1}{2} \|W_{x^n} - W_{{x'}^n}\|_1 \le \epsilon$,
   $$\mathrm{Tr}(W_{{x'}^n} \Pi_{x^n}^\delta) \le \eta(|B|, \delta) +
     2\epsilon \left(1 + 2^{2\delta\sqrt{n}} 2^{S(W_{x^n}) - S(W_{{x'}^n})}\right)$$
   (`quantum_hypothesis_testing_lemma`).
4. **Quantum DI Code Construction from Output Packing (Theorem IV.1)**:
   given $N$ codewords $u_j \in \mathcal{X}^n$ whose output states form a packing
   $1 - \frac{1}{2} \|W_{u_j}^n - W_{u_k}^n\|_1 \le 2^{-3\delta\sqrt{n}}$ ($j \ne k$), extracting
   an entropy-bucket subcode $\mathcal{C} \subseteq [N]$ of cardinality
   $|\mathcal{C}| \ge N / \lceil n \log_2 |B| \rceil$ with codewords $u_j$ and decoders
   $E_j = \Pi_{u_j}^\delta$ ($j \in \mathcal{C}$), $\lambda_1 = \eta(|B|, \delta)$, and
   $\lambda_2 = \eta(|B|, \delta) + 6 \cdot 2^{-\delta\sqrt{n}}$
   (`exists_diCode_of_output_packing`).

## Main declarations

- `Papers.arxiv_2504_20991.helstromProjector`,
  `Papers.arxiv_2504_20991.traceNorm_eq_re_trace_abs`
- `Papers.arxiv_2504_20991.one_sub_half_traceNorm_sub_eq_add_re_trace`,
  `Papers.arxiv_2504_20991.re_trace_mul_one_sub_helstromProjector_le`,
  `Papers.arxiv_2504_20991.re_trace_mul_helstromProjector_le`
- `Papers.arxiv_2504_20991.pinching_posSemidef_le`,
  `Papers.arxiv_2504_20991.pinching_effect_le`
- `Papers.arxiv_2504_20991.quantum_hypothesis_testing_lemma`
- `Papers.arxiv_2504_20991.exists_diCode_of_output_packing`

## Source correspondence

- Section III, Equation (4):
  `re_trace_mul_one_sub_helstromProjector_le`, `re_trace_mul_helstromProjector_le`
- Section III, Equation (5):
  `pinching_posSemidef_le`, `pinching_effect_le`
- Section III, Equations (6)–(7) and Lemma III.1: `quantum_hypothesis_testing_lemma`
- Section IV, Theorem IV.1:
  `exists_diCode_of_output_packing`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_20991

open Filter Matrix Set Topology
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Kronecker MatrixOrder NNReal
open scoped Matrix.Norms.Frobenius

/-! ### 1. Trace Monotonicity, Trace Norm, and Helstrom Optimal Projector -/

/-- If $X$ and $Y$ are positive semidefinite matrices, then
$\mathrm{re}\,\mathrm{Tr}(X Y) \ge 0$. -/
theorem re_trace_mul_nonneg_of_posSemidef {m : Type*} [Fintype m]
    {X Y : Matrix m m ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ RCLike.re (X * Y).trace := by
  classical
  have hcfc : cfc (fun t : ℝ ↦ t) X * cfc (fun t : ℝ ↦ t) Y = X * Y := by
    rw [cfc_id' ℝ X hX.isHermitian.isSelfAdjoint, cfc_id' ℝ Y hY.isHermitian.isSelfAdjoint]
  have htr := hX.isHermitian.re_trace_cfc_mul_cfc hY.isHermitian (fun t : ℝ ↦ t) (fun t : ℝ ↦ t)
  rw [hcfc] at htr
  rw [htr]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (mul_nonneg (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg j)) (sq_nonneg _)

/-- Right Loewner monotonicity of trace against a positive semidefinite matrix $X \ge 0$: if
$A \le B$ (i.e., $(B - A).\mathrm{PosSemidef}$), then
$\mathrm{re}\,\mathrm{Tr}(X A) \le \mathrm{re}\,\mathrm{Tr}(X B)$. -/
theorem re_trace_mul_le_of_posSemidef_left {m : Type*} [Fintype m]
    {X A B : Matrix m m ℂ} (hX : X.PosSemidef) (hAB : (B - A).PosSemidef) :
    RCLike.re (X * A).trace ≤ RCLike.re (X * B).trace := by
  have hnn := re_trace_mul_nonneg_of_posSemidef hX hAB
  rw [Matrix.mul_sub, Matrix.trace_sub, map_sub] at hnn
  linarith

/-- Left Loewner monotonicity of trace against a positive semidefinite matrix $Y \ge 0$: if
$A \le B$ (i.e., $(B - A).\mathrm{PosSemidef}$), then
$\mathrm{re}\,\mathrm{Tr}(A Y) \le \mathrm{re}\,\mathrm{Tr}(B Y)$. -/
theorem re_trace_mul_le_of_posSemidef_right {m : Type*} [Fintype m]
    {A B Y : Matrix m m ℂ} (hAB : (B - A).PosSemidef) (hY : Y.PosSemidef) :
    RCLike.re (A * Y).trace ≤ RCLike.re (B * Y).trace := by
  rw [Matrix.trace_mul_comm A Y, Matrix.trace_mul_comm B Y]
  exact re_trace_mul_le_of_posSemidef_left hY hAB

attribute [local instance] Classical.propDecidable in
/-- Trace-of-modulus formula for the canonical `Matrix.traceNorm`:
$\|A\|_1 = \mathrm{re}\,\mathrm{Tr}(|A|)$. -/
theorem traceNorm_eq_re_trace_abs {m : Type*} [Fintype m] (A : Matrix m m ℂ) :
    Matrix.traceNorm A = RCLike.re (CFC.abs A).trace := by
  rw [Matrix.traceNorm_eq_sum_singularValues, ← Matrix.schattenNorm_one,
    Matrix.schattenNorm_eq_re_trace_rpow,
    CFC.rpow_one (CFC.abs A) (CFC.abs_nonneg A), one_div_one, Real.rpow_one]

/-- For a Hermitian matrix $A$, `CFC.abs A` equals `cfc (abs : ℝ → ℝ) A`. -/
theorem isHermitian_abs_eq_cfc_abs {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    CFC.abs A = cfc (abs : ℝ → ℝ) A := by
  have hsq : Aᴴ * A = cfc (fun t : ℝ ↦ t ^ 2) A := by
    rw [hA.eq, sq_eq_mul_self_fun]
    conv_lhs => rw [← cfc_id' ℝ A hA.isSelfAdjoint]
    rw [← cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) A
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  have hG : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  rw [CFC.abs, star_eq_conjTranspose, CFC.sqrt_eq_real_sqrt _ hG.nonneg, cfcₙ_eq_cfc, hsq,
    ← cfc_comp (g := Real.sqrt) (f := fun t : ℝ ↦ t ^ 2) (a := A)
      (hg := Real.continuous_sqrt.continuousOn) (hf := A.finite_real_spectrum.continuousOn _)
      (ha := hA.isSelfAdjoint)]
  exact cfc_congr fun t _ ↦ Real.sqrt_sq_eq_abs t
where
  sq_eq_mul_self_fun : (fun t : ℝ ↦ t ^ 2) = (fun t : ℝ ↦ t * t) := by
    funext t; exact sq t

/-- The **Helstrom optimal projector** $S = \{A \ge 0\}$ of a Hermitian matrix $A$, defined via the
continuous functional calculus as the spectral projector $\mathrm{cfc}(\mathbf{1}_{[0, \infty)})(A)$
onto the nonnegative eigenspaces of $A$. -/
def helstromProjector {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    Matrix m m ℂ :=
  cfc ((Set.Ici (0 : ℝ)).indicator 1) A

/-- Definitional expansion of `helstromProjector`. -/
theorem helstromProjector_def {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    helstromProjector A = cfc ((Set.Ici (0 : ℝ)).indicator 1) A := rfl

private lemma ici_indicator_nonneg (t : ℝ) :
    0 ≤ (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) t := by
  by_cases ht : (0 : ℝ) ≤ t <;> simp [Set.mem_Ici, ht]

private lemma ici_indicator_le_one (t : ℝ) :
    (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) t ≤ 1 := by
  by_cases ht : (0 : ℝ) ≤ t <;> simp [Set.mem_Ici, ht]

private lemma ici_indicator_mul_self (t : ℝ) :
    (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) t *
      (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) t =
    (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) t := by
  by_cases ht : (0 : ℝ) ≤ t <;> simp [Set.mem_Ici, ht]

/-- The Helstrom projector is positive semidefinite. -/
theorem posSemidef_helstromProjector {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) :
    (helstromProjector A).PosSemidef :=
  Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ ici_indicator_nonneg t

/-- The Helstrom projector is Hermitian. -/
theorem isHermitian_helstromProjector {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) :
    (helstromProjector A).IsHermitian :=
  (posSemidef_helstromProjector A).isHermitian

/-- Idempotency of the Helstrom projector: $S^2 = S$. -/
@[simp]
theorem helstromProjector_mul_self {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) :
    helstromProjector A * helstromProjector A = helstromProjector A := by
  rw [helstromProjector_def]
  set ind := (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)
  rw [← cfc_mul ind ind A (A.finite_real_spectrum.continuousOn ind)
    (A.finite_real_spectrum.continuousOn ind)]
  exact cfc_congr fun t _ ↦ ici_indicator_mul_self t

/-- The complementary Helstrom projector $1 - S$ is positive semidefinite for any Hermitian $A$. -/
theorem one_sub_helstromProjector_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    (1 - helstromProjector A).PosSemidef := by
  set ind := (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)
  have hsub : 1 - helstromProjector A = cfc (fun t : ℝ ↦ 1 - ind t) A := by
    rw [helstromProjector_def, ← cfc_const_one ℝ A hA.isSelfAdjoint,
      ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) ind A
        (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  rw [hsub]
  exact Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ sub_nonneg.mpr (ici_indicator_le_one t)

/-- The Helstrom projector of a Hermitian matrix is a quantum effect ($0 \le S \le \mathbf{1}$). -/
theorem isEffect_helstromProjector {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    (helstromProjector A).PosSemidef ∧ (1 - helstromProjector A).PosSemidef :=
  ⟨posSemidef_helstromProjector A, one_sub_helstromProjector_posSemidef hA⟩

/-- Idempotency of the complementary Helstrom projector: $(1 - S)^2 = 1 - S$. -/
@[simp]
theorem one_sub_helstromProjector_mul_self {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) :
    (1 - helstromProjector A) * (1 - helstromProjector A) = 1 - helstromProjector A := by
  rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one, helstromProjector_mul_self, sub_self,
    sub_zero]

/-- For a Hermitian matrix $A$ and its Helstrom projector $S$, $|A| = A S - A (1 - S)$. -/
theorem abs_eq_mul_helstromProjector_sub {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    CFC.abs A = A * helstromProjector A - A * (1 - helstromProjector A) := by
  set ind := (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)
  have h1 : A * helstromProjector A = cfc (fun t : ℝ ↦ t * ind t) A := by
    rw [helstromProjector_def, hA.mul_cfc]
  have h2 : A * (1 - helstromProjector A) = cfc (fun t : ℝ ↦ t - t * ind t) A := by
    rw [mul_sub, mul_one, h1]
    conv_lhs => enter [1]; rw [← cfc_id' ℝ A hA.isSelfAdjoint]
    rw [← cfc_sub (fun t : ℝ ↦ t) (fun t : ℝ ↦ t * ind t) A
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  rw [isHermitian_abs_eq_cfc_abs hA, h1, h2,
    ← cfc_sub (fun t : ℝ ↦ t * ind t) (fun t : ℝ ↦ t - t * ind t) A
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun t _ ↦ ?_
  by_cases ht : (0 : ℝ) ≤ t
  · simp [ind, Set.mem_Ici, ht, abs_of_nonneg ht]
  · have hlt : t < 0 := lt_of_not_ge ht
    simp [ind, Set.mem_Ici, ht, abs_of_neg hlt]

/-- **Variational upper bound for the trace norm**: for any Hermitian matrix $A$ and any quantum
effect $0 \le E \le \mathbf{1}$,
$$\mathrm{re}\,\mathrm{Tr}(A E) \le \mathrm{re}\,\mathrm{Tr}(A\,\mathrm{helstromProjector}\,A).$$ -/
theorem re_trace_mul_le_helstromProjector {m : Type*} [Fintype m] [DecidableEq m]
    {A E : Matrix m m ℂ} (hA : A.IsHermitian) (hE : E.PosSemidef ∧ (1 - E).PosSemidef) :
    RCLike.re (A * E).trace ≤ RCLike.re (A * helstromProjector A).trace := by
  set ind := (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)
  have hAP_psd : (A * helstromProjector A).PosSemidef := by
    rw [helstromProjector_def, hA.mul_cfc]
    refine Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ ?_
    by_cases ht : (0 : ℝ) ≤ t <;> simp [Set.mem_Ici, ht]
  have hAQ_psd : (-(A * (1 - helstromProjector A))).PosSemidef := by
    have hrew : -(A * (1 - helstromProjector A)) = cfc (fun t : ℝ ↦ t * ind t - t) A := by
      rw [mul_sub, mul_one, helstromProjector_def, hA.mul_cfc, neg_sub]
      conv_lhs => enter [2]; rw [← cfc_id' ℝ A hA.isSelfAdjoint]
      rw [← cfc_sub (fun t : ℝ ↦ t * ind t) (fun t : ℝ ↦ t) A
        (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
    rw [hrew]
    refine Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ ?_
    by_cases ht : (0 : ℝ) ≤ t
    · simp [ind, Set.mem_Ici, ht]
    · simp [ind, Set.mem_Ici, ht]; linarith
  have hdecomp : A = A * helstromProjector A - (-(A * (1 - helstromProjector A))) := by
    rw [sub_neg_eq_add, ← mul_add, add_sub_cancel, mul_one]
  have h1 : RCLike.re (A * helstromProjector A * E).trace ≤
      RCLike.re (A * helstromProjector A * 1).trace :=
    re_trace_mul_le_of_posSemidef_left hAP_psd (by simpa using hE.2)
  have h2 : 0 ≤ RCLike.re (-(A * (1 - helstromProjector A)) * E).trace :=
    re_trace_mul_nonneg_of_posSemidef hAQ_psd hE.1
  have htr : RCLike.re (A * E).trace =
      RCLike.re (A * helstromProjector A * E).trace -
        RCLike.re (-(A * (1 - helstromProjector A)) * E).trace := by
    conv_lhs => rw [hdecomp]
    rw [sub_mul, Matrix.trace_sub, map_sub]
  rw [mul_one] at h1
  linarith

/-- **Helstrom trace-norm identity** for two density matrices $\rho, \sigma$: with
$S = \mathrm{helstromProjector}(\rho - \sigma)$,
$$1 - \frac{1}{2} \|\rho - \sigma\|_1 =
  \mathrm{re}\,\mathrm{Tr}(\rho (\mathbf{1} - S)) + \mathrm{re}\,\mathrm{Tr}(\sigma S).$$ -/
theorem one_sub_half_traceNorm_sub_eq_add_re_trace {m : Type*} [Fintype m] [DecidableEq m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    1 - (1 / 2 : ℝ) * Matrix.traceNorm (ρ - σ) =
      RCLike.re (ρ * (1 - helstromProjector (ρ - σ))).trace +
        RCLike.re (σ * helstromProjector (ρ - σ)).trace := by
  set A := ρ - σ
  have hA : A.IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  set S := helstromProjector A
  have htrA : RCLike.re A.trace = 0 := by
    change RCLike.re (ρ - σ).trace = 0
    rw [Matrix.trace_sub, map_sub, hρ.re_trace, hσ.re_trace, sub_self]
  have hAS_add : A * S + A * (1 - S) = A := by
    rw [← mul_add, add_sub_cancel, mul_one]
  have htr_sum : RCLike.re (A * S).trace + RCLike.re (A * (1 - S)).trace = 0 := by
    rw [← map_add, ← Matrix.trace_add, hAS_add, htrA]
  have hnorm : Matrix.traceNorm A = 2 * RCLike.re (A * S).trace := by
    rw [traceNorm_eq_re_trace_abs, abs_eq_mul_helstromProjector_sub hA,
      Matrix.trace_sub, map_sub]
    linarith
  have hAS_expand : RCLike.re (A * S).trace =
      1 - RCLike.re (ρ * (1 - S)).trace - RCLike.re (σ * S).trace := by
    have hρS : RCLike.re (ρ * S).trace + RCLike.re (ρ * (1 - S)).trace = 1 := by
      rw [← map_add, ← Matrix.trace_add, ← mul_add, add_sub_cancel, mul_one, hρ.re_trace]
    have hsub : RCLike.re (A * S).trace = RCLike.re (ρ * S).trace - RCLike.re (σ * S).trace := by
      change RCLike.re ((ρ - σ) * S).trace = _
      rw [sub_mul, Matrix.trace_sub, map_sub]
    linarith
  linarith

/-- **Variational inequality for trace distance between density matrices**: for any two density
matrices $\rho, \sigma$ and any quantum effect $0 \le E \le \mathbf{1}$,
$$\mathrm{re}\,\mathrm{Tr}(\rho E) - \mathrm{re}\,\mathrm{Tr}(\sigma E) \le
  \frac{1}{2} \|\rho - \sigma\|_1.$$ -/
theorem re_trace_mul_sub_le_half_traceNorm {m : Type*} [Fintype m] [DecidableEq m]
    {ρ σ E : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hE : E.PosSemidef ∧ (1 - E).PosSemidef) :
    RCLike.re (ρ * E).trace - RCLike.re (σ * E).trace ≤ (1 / 2 : ℝ) * Matrix.traceNorm (ρ - σ) := by
  set A := ρ - σ
  have hA : A.IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  set S := helstromProjector A
  have hle := re_trace_mul_le_helstromProjector hA hE
  have hAE : RCLike.re (A * E).trace = RCLike.re (ρ * E).trace - RCLike.re (σ * E).trace := by
    change RCLike.re ((ρ - σ) * E).trace = _
    rw [sub_mul, Matrix.trace_sub, map_sub]
  have htrA : RCLike.re A.trace = 0 := by
    change RCLike.re (ρ - σ).trace = 0
    rw [Matrix.trace_sub, map_sub, hρ.re_trace, hσ.re_trace, sub_self]
  have hAS_add : A * S + A * (1 - S) = A := by
    rw [← mul_add, add_sub_cancel, mul_one]
  have htr_sum : RCLike.re (A * S).trace + RCLike.re (A * (1 - S)).trace = 0 := by
    rw [← map_add, ← Matrix.trace_add, hAS_add, htrA]
  have hnorm : Matrix.traceNorm A = 2 * RCLike.re (A * S).trace := by
    rw [traceNorm_eq_re_trace_abs, abs_eq_mul_helstromProjector_sub hA,
      Matrix.trace_sub, map_sub]
    linarith
  linarith

/-- **Section III, Equation (4), first inequality**: if
$1 - \frac{1}{2} \|\rho - \sigma\|_1 \le \epsilon$, then
$\mathrm{re}\,\mathrm{Tr}(\rho(\mathbf{1} - S)) \le \epsilon$. -/
theorem re_trace_mul_one_sub_helstromProjector_le {m : Type*} [Fintype m] [DecidableEq m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {ε : ℝ} (hdist : 1 - (1 / 2 : ℝ) * Matrix.traceNorm (ρ - σ) ≤ ε) :
    RCLike.re (ρ * (1 - helstromProjector (ρ - σ))).trace ≤ ε := by
  have hid := one_sub_half_traceNorm_sub_eq_add_re_trace hρ hσ
  have hnn : 0 ≤ RCLike.re (σ * helstromProjector (ρ - σ)).trace :=
    re_trace_mul_nonneg_of_posSemidef hσ.posSemidef (posSemidef_helstromProjector (ρ - σ))
  linarith

/-- **Section III, Equation (4), second inequality**: if
$1 - \frac{1}{2} \|\rho - \sigma\|_1 \le \epsilon$, then
$\mathrm{re}\,\mathrm{Tr}(\sigma S) \le \epsilon$. -/
theorem re_trace_mul_helstromProjector_le {m : Type*} [Fintype m] [DecidableEq m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {ε : ℝ} (hdist : 1 - (1 / 2 : ℝ) * Matrix.traceNorm (ρ - σ) ≤ ε) :
    RCLike.re (σ * helstromProjector (ρ - σ)).trace ≤ ε := by
  have hid := one_sub_half_traceNorm_sub_eq_add_re_trace hρ hσ
  have hA : (ρ - σ).IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  have hnn : 0 ≤ RCLike.re (ρ * (1 - helstromProjector (ρ - σ))).trace :=
    re_trace_mul_nonneg_of_posSemidef hρ.posSemidef (one_sub_helstromProjector_posSemidef hA)
  linarith

/-! ### 2. Pinching Inequality, Section III Equation (5) -/

/-- **Pinching inequality, first step** (Section III, Equation (5)): for any
positive semidefinite matrix $P \ge 0$ and any Hermitian matrix $S$,
$$P \le 2 S P S + 2 (\mathbf{1} - S) P (\mathbf{1} - S).$$ -/
theorem pinching_posSemidef_le {m : Type*} [Fintype m] [DecidableEq m]
    {P S : Matrix m m ℂ} (hP : P.PosSemidef) (hS : S.IsHermitian) :
    ((2 : ℝ) • (S * P * S) + (2 : ℝ) • ((1 - S) * P * (1 - S)) - P).PosSemidef := by
  have h2S : ((2 : ℂ) • S - 1)ᴴ = (2 : ℂ) • S - 1 := by
    rw [conjTranspose_sub, conjTranspose_smul, hS.eq, conjTranspose_one]
    simp
  have hid :
      (2 : ℝ) • (S * P * S) + (2 : ℝ) • ((1 - S) * P * (1 - S)) - P =
        ((2 : ℂ) • S - 1) * P * ((2 : ℂ) • S - 1)ᴴ := by
    rw [h2S]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    push_cast
    ring
  rw [hid]
  exact hP.mul_mul_conjTranspose_same ((2 : ℂ) • S - 1)

/-- **Pinching inequality, second step** (Section III, Equation (5)): for any
quantum effect $0 \le P \le \mathbf{1}$ and any Hermitian idempotent projector $S$
($S^2 = S = S^H$),
$$P \le 2 S + 2 (\mathbf{1} - S) P (\mathbf{1} - S).$$ -/
theorem pinching_effect_le {m : Type*} [Fintype m] [DecidableEq m]
    {P S : Matrix m m ℂ} (hP : P.PosSemidef ∧ (1 - P).PosSemidef) (hS : S.IsHermitian)
    (hS_idem : S * S = S) :
    ((2 : ℝ) • S + (2 : ℝ) • ((1 - S) * P * (1 - S)) - P).PosSemidef := by
  have h1 := pinching_posSemidef_le hP.1 hS
  have h2 : ((2 : ℝ) • (S * (1 - P) * S)).PosSemidef := by
    have hconj : S * (1 - P) * S = S * (1 - P) * Sᴴ := by rw [hS.eq]
    rw [hconj]
    exact (hP.2.mul_mul_conjTranspose_same S).smul zero_le_two
  have hsum :
      (2 : ℝ) • S + (2 : ℝ) • ((1 - S) * P * (1 - S)) - P =
        ((2 : ℝ) • (S * P * S) + (2 : ℝ) • ((1 - S) * P * (1 - S)) - P) +
          (2 : ℝ) • (S * (1 - P) * S) := by
    have hS1 : S * (1 - P) * S = S - S * P * S := by
      rw [mul_sub, sub_mul, mul_one, hS_idem]
    rw [hS1, smul_sub]
    abel
  rw [hsum]
  exact h1.add h2

/-! ### 3. Section III, Lemma III.1: Quantum Hypothesis Testing Lemma -/

/-- **Quantum Hypothesis Testing Lemma** (Section III, Lemma III.1): for $n$
uses of a cq-channel $W : X \to \mathcal{S}(B)$, $0 < \delta \le \sqrt{n} \log_2 |B|$, and two input
sequences $x^n, {x'}^n \in X^n$ with $1 - \frac{1}{2} \|W_{x^n} - W_{{x'}^n}\|_1 \le \epsilon$,
$$\mathrm{Tr}(W_{{x'}^n} \Pi_{x^n}^\delta) \le \eta(|B|, \delta) +
  2\epsilon \left(1 + 2^{2\delta\sqrt{n}} 2^{S(W_{x^n}) - S(W_{{x'}^n})}\right).$$ -/
theorem quantum_hypothesis_testing_lemma {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) {δ ε : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.sqrt n * Real.logb 2 (Fintype.card B))
    (x x' : Fin n → X)
    (hdist : 1 - (1 / 2 : ℝ) *
      Matrix.traceNorm (cqChannelExtend W n x - cqChannelExtend W n x') ≤ ε) :
    RCLike.re (cqChannelExtend W n x' * entropyTypicalProjector W n δ x).trace ≤
      typicalityError (Fintype.card B) δ +
        2 * ε * (1 + (2 : ℝ) ^ (2 * δ * Real.sqrt n) *
          (2 : ℝ) ^ (Matrix.vonNeumannEntropyTwo (cqChannelExtend W n x) -
            Matrix.vonNeumannEntropyTwo (cqChannelExtend W n x'))) := by
  set ρ := cqChannelExtend W n x
  set σ := cqChannelExtend W n x'
  have hρ : ρ.IsDensityMatrix := hW.isDensityMatrix_cqChannelExtend n x
  have hσ : σ.IsDensityMatrix := hW.isDensityMatrix_cqChannelExtend n x'
  set Px := entropyTypicalProjector W n δ x
  set Px' := entropyTypicalProjector W n δ x'
  set Wtx := truncatedState W n δ x
  set Wtx' := truncatedState W n δ x'
  set S := helstromProjector (ρ - σ)
  set Sx := Matrix.vonNeumannEntropyTwo ρ
  set Sx' := Matrix.vonNeumannEntropyTwo σ
  set η := typicalityError (Fintype.card B) δ
  have hS_herm : S.IsHermitian := isHermitian_helstromProjector (ρ - σ)
  have hS_idem : S * S = S := helstromProjector_mul_self (ρ - σ)
  have hS_psd : S.PosSemidef := posSemidef_helstromProjector (ρ - σ)
  have h1S_psd : (1 - S).PosSemidef :=
    one_sub_helstromProjector_posSemidef (hρ.isHermitian.sub hσ.isHermitian)
  have h1S_herm : (1 - S).IsHermitian := h1S_psd.isHermitian
  have h1S_idem : (1 - S) * (1 - S) = 1 - S := one_sub_helstromProjector_mul_self (ρ - σ)
  have hPx_eff : Px.PosSemidef ∧ (1 - Px).PosSemidef :=
    hW.isEffect_entropyTypicalProjector n δ x
  have hPx_herm : Px.IsHermitian := isHermitian_entropyTypicalProjector W n δ x
  have hPx_idem : Px * Px = Px := entropyTypicalProjector_mul_self W n δ x
  have hWtx_psd : Wtx.PosSemidef := hW.posSemidef_truncatedState n δ x
  have hWtx'_psd : Wtx'.PosSemidef := hW.posSemidef_truncatedState n δ x'
  -- Eq. (4): Tr(W_{x^n} (1 - S)) ≤ ε and Tr(W_{x'^n} S) ≤ ε
  have htr_1S : RCLike.re (ρ * (1 - S)).trace ≤ ε :=
    re_trace_mul_one_sub_helstromProjector_le hρ hσ hdist
  have htr_S : RCLike.re (σ * S).trace ≤ ε :=
    re_trace_mul_helstromProjector_le hρ hσ hdist
  have hε_nonneg : 0 ≤ ε :=
    (re_trace_mul_nonneg_of_posSemidef hσ.posSemidef hS_psd).trans htr_S
  -- Eq. (6): Split Tr(W_{x'^n} Π_{x^n}^δ)
  have hsplit :
      RCLike.re (σ * Px).trace =
        RCLike.re (Wtx' * Px).trace + RCLike.re ((σ - Wtx') * Px).trace := by
    rw [sub_mul, Matrix.trace_sub, map_sub]; ring
  -- Second term bound: Tr((W_{x'^n} - W̃_{x'^n}) Π_{x^n}^δ) ≤ η
  have hterm2 : RCLike.re ((σ - Wtx') * Px).trace ≤ η := by
    have hdiff_psd : (σ - Wtx').PosSemidef := hW.truncatedState_le_cqChannelExtend n δ x'
    have hle1 : RCLike.re ((σ - Wtx') * Px).trace ≤ RCLike.re ((σ - Wtx') * 1).trace :=
      re_trace_mul_le_of_posSemidef_left hdiff_psd (by simpa using hPx_eff.2)
    have hWtx'_eq :
        Wtx'.trace = (cqChannelExtend W n x' * entropyTypicalProjector W n δ x').trace := by
      dsimp [Wtx']
      rw [hW.truncatedState_eq_mul n δ x']
    rw [mul_one, Matrix.trace_sub, map_sub, hσ.re_trace, hWtx'_eq] at hle1
    have htyp := hW.re_trace_mul_entropyTypicalProjector_ge n hδ_pos hδ_le x'
    linarith
  -- Eq. (7): Pinching bound on Tr(W̃_{x'^n} Π_{x^n}^δ)
  have hpinch := pinching_effect_le hPx_eff hS_herm hS_idem
  have hstep1 :
      RCLike.re (Wtx' * Px).trace ≤
        2 * RCLike.re (Wtx' * S).trace + 2 * RCLike.re (Wtx' * ((1 - S) * Px * (1 - S))).trace := by
    have hle := re_trace_mul_le_of_posSemidef_left hWtx'_psd hpinch
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, map_add, RCLike.smul_re, RCLike.smul_re] at hle
    exact hle
  have hWtx'_S : RCLike.re (Wtx' * S).trace ≤ ε :=
    (re_trace_mul_le_of_posSemidef_right
      (hW.truncatedState_le_cqChannelExtend n δ x') hS_psd).trans htr_S
  -- Sandwich bound on Tr(Px (1 - S) Px) via Eq. (3) lower bound
  have hP1SP_psd : (Px * (1 - S) * Px).PosSemidef := by
    have hconj : Px * (1 - S) * Px = Px * (1 - S) * Pxᴴ := by rw [hPx_herm.eq]
    rw [hconj]; exact h1S_psd.mul_mul_conjTranspose_same Px
  have hWtx_1S : RCLike.re (Wtx * (Px * (1 - S) * Px)).trace ≤ ε := by
    have htr_eq : (Wtx * (Px * (1 - S) * Px)).trace = (Wtx * (1 - S)).trace := by
      dsimp [Wtx]
      rw [truncatedState_def]
      calc (Px * ρ * Px * (Px * (1 - S) * Px)).trace
          = (Px * (Px * ρ * Px * (Px * (1 - S)))).trace := by
            rw [← Matrix.mul_assoc (Px * ρ * Px) (Px * (1 - S)) Px,
              Matrix.trace_mul_comm _ Px]
        _ = (Px * ρ * Px * (1 - S)).trace := by
            rw [← Matrix.mul_assoc (Px * ρ * Px) Px (1 - S),
              Matrix.mul_assoc (Px * ρ) Px Px, hPx_idem,
              ← Matrix.mul_assoc Px (Px * ρ * Px) (1 - S),
              ← Matrix.mul_assoc Px (Px * ρ) Px,
              ← Matrix.mul_assoc Px Px ρ, hPx_idem]
    rw [htr_eq]
    exact (re_trace_mul_le_of_posSemidef_right
      (hW.truncatedState_le_cqChannelExtend n δ x) h1S_psd).trans htr_1S
  set c_lo : ℝ := (2 : ℝ) ^ (-Sx - δ * Real.sqrt n)
  have hc_lo_pos : 0 < c_lo := Real.rpow_pos_of_pos two_pos _
  have hAEP_lo :=
    re_trace_mul_le_of_posSemidef_right
      (hW.smul_entropyTypicalProjector_le_truncatedState n δ x) hP1SP_psd
  have htr_P1SP :
      ((c_lo • Px) * (Px * (1 - S) * Px)).trace = c_lo • (Px * (1 - S) * Px).trace := by
    rw [Matrix.smul_mul, Matrix.trace_smul]
    congr 1
    rw [← Matrix.mul_assoc Px (Px * (1 - S)) Px, ← Matrix.mul_assoc Px Px (1 - S), hPx_idem]
  rw [htr_P1SP, RCLike.smul_re] at hAEP_lo
  have hP1SP_bound :
      RCLike.re (Px * (1 - S) * Px).trace ≤ ε * (2 : ℝ) ^ (Sx + δ * Real.sqrt n) := by
    have h1 : c_lo * RCLike.re (Px * (1 - S) * Px).trace ≤ ε := hAEP_lo.trans hWtx_1S
    have hinv : (c_lo)⁻¹ = (2 : ℝ) ^ (Sx + δ * Real.sqrt n) := by
      dsimp [c_lo]; rw [← Real.rpow_neg two_pos.le]; congr 1; ring
    have h2 := (le_div_iff₀' hc_lo_pos).mpr h1
    rwa [div_eq_mul_inv, hinv] at h2
  -- Cyclicity identity: Tr((1 - S) Px (1 - S)) = Tr(Px (1 - S) Px)
  have hcyc : ((1 - S) * Px * (1 - S)).trace = (Px * (1 - S) * Px).trace := by
    calc ((1 - S) * Px * (1 - S)).trace
        = ((1 - S) * (1 - S) * Px).trace := by
          rw [Matrix.trace_mul_comm ((1 - S) * Px) (1 - S), ← Matrix.mul_assoc]
      _ = ((1 - S) * Px).trace := by rw [h1S_idem]
      _ = ((1 - S) * (Px * Px)).trace := by rw [hPx_idem]
      _ = (Px * (1 - S) * Px).trace := by
          rw [← Matrix.mul_assoc (1 - S) Px Px, Matrix.trace_mul_comm ((1 - S) * Px) Px,
            ← Matrix.mul_assoc]
  -- Upper bound on Tr(W̃_{x'^n} (1 - S) Px (1 - S)) via Eq. (3) upper bound
  have h1SP1S_psd : ((1 - S) * Px * (1 - S)).PosSemidef := by
    have hconj : (1 - S) * Px * (1 - S) = (1 - S) * Px * (1 - S)ᴴ := by rw [h1S_herm.eq]
    rw [hconj]; exact hPx_eff.1.mul_mul_conjTranspose_same (1 - S)
  set c_hi : ℝ := (2 : ℝ) ^ (-Sx' + δ * Real.sqrt n)
  have hc_hi_pos : 0 < c_hi := Real.rpow_pos_of_pos two_pos _
  have hWtx'_le_chi_one : (c_hi • (1 : Matrix (Fin n → B) (Fin n → B) ℂ) - Wtx').PosSemidef := by
    have h1 := hW.truncatedState_le_smul_entropyTypicalProjector n δ x'
    have h2 : (c_hi • (1 : Matrix (Fin n → B) (Fin n → B) ℂ) - c_hi • Px').PosSemidef := by
      rw [← smul_sub]
      exact (one_sub_entropyTypicalProjector_posSemidef hW n δ x').smul hc_hi_pos.le
    have hsum :
        c_hi • (1 : Matrix (Fin n → B) (Fin n → B) ℂ) - Wtx' =
          (c_hi • 1 - c_hi • Px') + (c_hi • Px' - Wtx') := by abel
    rw [hsum]; exact h2.add h1
  have hAEP_hi := re_trace_mul_le_of_posSemidef_right hWtx'_le_chi_one h1SP1S_psd
  rw [Matrix.smul_mul, one_mul, Matrix.trace_smul, RCLike.smul_re, hcyc] at hAEP_hi
  have hWtx'_1SP1S_bound :
      RCLike.re (Wtx' * ((1 - S) * Px * (1 - S))).trace ≤
        ε * ((2 : ℝ) ^ (2 * δ * Real.sqrt n) * (2 : ℝ) ^ (Sx - Sx')) := by
    have hexp :
        c_hi * (ε * (2 : ℝ) ^ (Sx + δ * Real.sqrt n)) =
          ε * ((2 : ℝ) ^ (2 * δ * Real.sqrt n) * (2 : ℝ) ^ (Sx - Sx')) := by
      dsimp [c_hi]
      rw [← mul_assoc, mul_comm c_hi ε, mul_assoc, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos]
      congr 2; ring
    exact hAEP_hi.trans ((mul_le_mul_of_nonneg_left hP1SP_bound hc_hi_pos.le).trans_eq hexp)
  linarith

/-! ### 4. Section IV, Theorem IV.1: Quantum DI Code Construction -/

/-- **Theorem IV.1**: for $n$ uses of a cq-channel
$W : X \to \mathcal{S}(B)$, let $0 < \delta \le \sqrt{n} \log_2 |B|$, and assume $N$ codewords
$u_j \in X^n$ whose output states form a packing in $\mathcal{S}(B^n)$ with pairwise distance
$1 - \frac{1}{2} \|W_{u_j}^n - W_{u_k}^n\|_1 \le 2^{-3\delta\sqrt{n}}$ for all $j \ne k$. Then
there exists a subset $\mathcal{C} \subseteq [N]$ of cardinality
$|\mathcal{C}| \ge N / \lceil n \log_2 |B| \rceil$ such that
$\{(u_j, E_j = \Pi_{u_j}^\delta) : j \in \mathcal{C}\}$ forms an
$(n, |\mathcal{C}|, \lambda_1, \lambda_2)$-DI code with $\lambda_1 = \eta(|B|, \delta)$ and
$\lambda_2 = \eta(|B|, \delta) + 6 \cdot 2^{-\delta\sqrt{n}}$. -/
theorem exists_diCode_of_output_packing {X B : Type*} [Fintype B]
    [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n N : ℕ) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.sqrt n * Real.logb 2 (Fintype.card B))
    (u : Fin N → Fin n → X)
    (hpack : ∀ j k : Fin N, j ≠ k →
      1 - (1 / 2 : ℝ) * Matrix.traceNorm (cqChannelExtend W n (u j) - cqChannelExtend W n (u k)) ≤
        (2 : ℝ) ^ (-3 * δ * Real.sqrt n)) :
    ∃ (C : Finset (Fin N)) (e : Fin C.card ≃ {j : Fin N // j ∈ C}),
      (N : ℝ) / (Nat.ceil ((n : ℝ) * Real.logb 2 (Fintype.card B)) : ℝ) ≤ (C.card : ℝ) ∧
      ∃ code : DICode W n C.card (typicalityError (Fintype.card B) δ)
          (typicalityError (Fintype.card B) δ + 6 * (2 : ℝ) ^ (-δ * Real.sqrt n)),
        (∀ i : Fin C.card, code.u i = u (e i).1) ∧
        (∀ i : Fin C.card, code.E i = entropyTypicalProjector W n δ (u (e i).1)) := by
  classical
  set S : ℕ := Nat.ceil ((n : ℝ) * Real.logb 2 (Fintype.card B))
  have hsqrt_pos : 0 < Real.sqrt n := by
    by_contra! hle
    have h0 : Real.sqrt n = 0 := le_antisymm hle (Real.sqrt_nonneg n)
    rw [h0, zero_mul] at hδ_le; linarith
  have hn_pos : 0 < (n : ℝ) := Real.sqrt_pos.mp hsqrt_pos
  have hlogB_pos : 0 < Real.logb 2 (Fintype.card B) := by
    by_contra! hle
    have : Real.sqrt n * Real.logb 2 (Fintype.card B) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hsqrt_pos.le hle
    linarith
  have hS_real_pos : 0 < (n : ℝ) * Real.logb 2 (Fintype.card B) := mul_pos hn_pos hlogB_pos
  have hS_pos : 0 < S := Nat.ceil_pos.mpr hS_real_pos
  have hS_cast_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  let H : Fin N → ℝ := fun j ↦ Matrix.vonNeumannEntropyTwo (cqChannelExtend W n (u j))
  have hH_nn (j : Fin N) : 0 ≤ H j := hW.vonNeumannEntropyTwo_cqChannelExtend_nonneg n (u j)
  have hH_le_S (j : Fin N) : H j ≤ (S : ℝ) :=
    (hW.vonNeumannEntropyTwo_cqChannelExtend_le n (u j)).trans (Nat.le_ceil _)
  let bucket : Fin N → Fin S := fun j ↦
    ⟨min ⌊H j⌋₊ (S - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hS_pos zero_lt_one)⟩
  have hbucket_bounds (j : Fin N) :
      ((bucket j).1 : ℝ) ≤ H j ∧ H j ≤ ((bucket j).1 : ℝ) + 1 := by
    dsimp [bucket]
    rcases lt_or_ge ⌊H j⌋₊ S with hlt | hge
    · have hmin : min ⌊H j⌋₊ (S - 1) = ⌊H j⌋₊ := min_eq_left (Nat.le_sub_one_of_lt hlt)
      rw [hmin]
      exact ⟨Nat.floor_le (hH_nn j), (Nat.lt_floor_add_one (H j)).le⟩
    · have hmin : min ⌊H j⌋₊ (S - 1) = S - 1 := min_eq_right (Nat.sub_le S 1 |>.trans hge)
      rw [hmin, Nat.cast_sub hS_pos, Nat.cast_one]
      have hfloor_ge : (S : ℝ) ≤ (⌊H j⌋₊ : ℝ) := by exact_mod_cast hge
      have hH_eq : H j = (S : ℝ) :=
        le_antisymm (hH_le_S j) (hfloor_ge.trans (Nat.floor_le (hH_nn j)))
      exact ⟨by linarith, by linarith⟩
  have hsum_fibers :
      (∑ s ∈ (Finset.univ : Finset (Fin S)),
        (Finset.univ.filter (fun j : Fin N ↦ bucket j = s)).card) = N := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise
        (f := bucket) (s := Finset.univ) (t := Finset.univ)
        (fun j _ ↦ Finset.mem_univ _)).symm
  have hne_S : (Finset.univ : Finset (Fin S)).Nonempty :=
    ⟨⟨0, hS_pos⟩, Finset.mem_univ _⟩
  have hsum_le :
      (∑ _s ∈ (Finset.univ : Finset (Fin S)), N) ≤
        ∑ s ∈ (Finset.univ : Finset (Fin S)),
          S * (Finset.univ.filter (fun j : Fin N ↦ bucket j = s)).card := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Finset.mul_sum, hsum_fibers]
  obtain ⟨s, -, hs_card⟩ :=
    Finset.exists_le_of_sum_le hne_S hsum_le
  let C : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ bucket j = s)
  have hC_card : (N : ℝ) / (S : ℝ) ≤ (C.card : ℝ) := by
    rw [div_le_iff₀ hS_cast_pos]
    have hnat : N ≤ C.card * S := by rw [mul_comm]; exact hs_card
    exact_mod_cast hnat
  let e : Fin C.card ≃ {j : Fin N // j ∈ C} := C.equivFin.symm
  have hH_diff (i₁ i₂ : Fin C.card) :
      H (e i₂).1 - H (e i₁).1 ≤ 1 := by
    have hb₁ : bucket (e i₁).1 = s := (Finset.mem_filter.mp (e i₁).2).2
    have hb₂ : bucket (e i₂).1 = s := (Finset.mem_filter.mp (e i₂).2).2
    have h₁ := hbucket_bounds (e i₁).1
    have h₂ := hbucket_bounds (e i₂).1
    rw [hb₁] at h₁
    rw [hb₂] at h₂
    linarith
  let code : DICode W n C.card (typicalityError (Fintype.card B) δ)
      (typicalityError (Fintype.card B) δ + 6 * (2 : ℝ) ^ (-δ * Real.sqrt n)) :=
    { u := fun i ↦ u (e i).1
      E := fun i ↦ entropyTypicalProjector W n δ (u (e i).1)
      effect := fun i ↦ hW.isEffect_entropyTypicalProjector n δ (u (e i).1)
      typeI_le := fun i ↦ hW.re_trace_mul_entropyTypicalProjector_ge n hδ_pos hδ_le (u (e i).1)
      typeII_le := fun i₁ i₂ hne ↦ by
        have hne' : (e i₁).1 ≠ (e i₂).1 :=
          fun h ↦ hne (e.injective (Subtype.ext h))
        have hqhtl := quantum_hypothesis_testing_lemma hW n hδ_pos hδ_le
          (u (e i₂).1) (u (e i₁).1) (hpack (e i₂).1 (e i₁).1 hne'.symm)
        have hdiff_le :
            (2 : ℝ) ^ (H (e i₂).1 - H (e i₁).1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (hH_diff i₁ i₂)
        rw [Real.rpow_one] at hdiff_le
        have h3_le_1 : (2 : ℝ) ^ (-3 * δ * Real.sqrt n) ≤ (2 : ℝ) ^ (-δ * Real.sqrt n) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [hsqrt_pos])
        have hprod_eq :
            (2 : ℝ) ^ (-3 * δ * Real.sqrt n) * (2 : ℝ) ^ (2 * δ * Real.sqrt n) =
              (2 : ℝ) ^ (-δ * Real.sqrt n) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        have hrem :
            2 * (2 : ℝ) ^ (-3 * δ * Real.sqrt n) *
                (1 + (2 : ℝ) ^ (2 * δ * Real.sqrt n) * (2 : ℝ) ^ (H (e i₂).1 - H (e i₁).1)) ≤
              6 * (2 : ℝ) ^ (-δ * Real.sqrt n) := by
          calc 2 * (2 : ℝ) ^ (-3 * δ * Real.sqrt n) *
                (1 + (2 : ℝ) ^ (2 * δ * Real.sqrt n) * (2 : ℝ) ^ (H (e i₂).1 - H (e i₁).1))
              ≤ 2 * (2 : ℝ) ^ (-3 * δ * Real.sqrt n) *
                (1 + (2 : ℝ) ^ (2 * δ * Real.sqrt n) * 2) := by
                gcongr
            _ = 2 * (2 : ℝ) ^ (-3 * δ * Real.sqrt n) +
                4 * ((2 : ℝ) ^ (-3 * δ * Real.sqrt n) * (2 : ℝ) ^ (2 * δ * Real.sqrt n)) := by
                ring
            _ = 2 * (2 : ℝ) ^ (-3 * δ * Real.sqrt n) + 4 * (2 : ℝ) ^ (-δ * Real.sqrt n) := by
                rw [hprod_eq]
            _ ≤ 2 * (2 : ℝ) ^ (-δ * Real.sqrt n) + 4 * (2 : ℝ) ^ (-δ * Real.sqrt n) := by
                gcongr
            _ = 6 * (2 : ℝ) ^ (-δ * Real.sqrt n) := by ring
        exact hqhtl.trans (by linarith) }
  exact ⟨C, e, hC_card, code, fun _ ↦ rfl, fun _ ↦ rfl⟩

end Papers.arxiv_2504_20991
