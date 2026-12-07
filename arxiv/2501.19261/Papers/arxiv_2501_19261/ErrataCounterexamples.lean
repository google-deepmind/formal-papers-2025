module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Iannotti, Gianluca Esposito,
   Lorenzo Campos Venuti, Alioscia Hamma, "Entanglement and Stabilizer entropies of random
   bipartite pure quantum states", arXiv:2501.19261 (v4), https://arxiv.org/abs/2501.19261v4, DOI:
   https://doi.org/10.22331/q-2025-07-21-1797. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19261.HaarMoments
public import Papers.arxiv_2501_19261.HaarCovariance
public import Papers.arxiv_2501_19261.SchmidtOrbitAverages
public import Papers.arxiv_2501_19261.BipartiteExampleAndDuality
public import Papers.arxiv_2501_19261.GaussianAndCorrelation
public import Papers.arxiv_2501_19261.PauliTwirl

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

This module formalizes genuine-carrier disproofs and non-vacuity checks under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) for the typographical and algebraic discrepancies
identified in `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v4`),
with all standing paper hypotheses intact:

1. **Standing-hypothesis non-vacuity**: `errataStandingHypotheses_nonvacuous` exhibits genuine
   pure states (computational basis states, golden product states, entangled witness, and
   Schmidt reference states), unitary Haar measures, and correlation parameters satisfying all
   standing assumptions jointly.
2. **Section 3, Eqs. (13)–(14) (lines 339–344)**:
   `erratum_goldenStateProduct_eq13_eq14_one_to_four` and
   `erratum_goldenStateProduct_eq13_eq14_zero` prove failure of the strict Rényi-2 inequality
   for $n \in \{0, 1, 2, 3, 4\}$ and failure of the linear stabilizer entropy bound for
   $n \in \{1, 2, 3, 4\}$ (with equality $0 = 0$ at $n = 0$).
3. **Section 4, Eq. (31) (line 544)**: `printedApprox31` and
   `erratum_approx31_discrepancy` show the missing $+\frac{864}{2^{5m}} \sum_i \lambda_i^4$ term
   yields an $O(2^{-5m})$ discrepancy beating $C / d^3$ for arbitrarily large $C$.
4. **Section 4, Eq. (32) (line 551)**: `printedApprox32` and `erratum_approx32_discrepancy` show
   the asymmetric expansion differs from $\bar{M}$ at order $O(1 / (d\,d_A))$, beating
   $C / (d^2 d_A^2)$ for arbitrarily large $C$.
5. **Section 4.1, Eq. (36) (line 640)**: `erratum_bhatiaDavis_eq36_discrepancy` witnesses on
   $1 + 1$ qubits that $\bar{M}^2 - \bar{M} < 0 \le \mathrm{Var}$, refuting
   $\mathrm{Var} \le \bar{M}^2 - \bar{M}$.
6. **Section 5, Eqs. (40) & (42) (lines 688 & 699)**: `printedPE2`,
   `printedPE2_eq_marginalELinPDFTwo_at_two_four`, and `erratum_printedPE2_discrepancy_at_eight`
   show agreement at $d_B \in \{2, 4\}$ and exact $1/4$ integral defect at $d_B = 8$ for both unit
   normalization and Eq. (42) Haar-mean recovery.
7. **Section 6, Eq. (47) (line 737)**: `erratum_antiFlatness_eq47_discrepancy`
   witnesses $\mu \neq 1$ and failure of the Eq. (47) identity with omitted $\mu$ at
   $n_A = n_B = 2$.
8. **Section 6, Eq. (48) (line 744)**: `erratum_schmidtDelta_asymptotic_discrepancy` proves
   $|\delta|$ exceeds $C / d^2$ for fixed $d_A = 4$ and arbitrarily large $n_B$.
9. **Appendix D (lines 1432 & 1620)**: `erratum_appD_eightCopy_discrepancy` computes the exact
   $n = 1$ 8-copy expectation $17/105$ versus the printed Eq. (1432) and Eq. (1620) value
   $68/105$.
10. **Appendix E (line 1754)**: `erratum_appE_sixCopy_discrepancy` computes the exact
    $1 + 1$-qubit 6-copy expectation $4/35$ versus the printed $d_A^4 d_B^3$ denominator value
    $1/280$.
11. **Appendix F (line 1771)**: `printedGaussianF` and
    `erratum_printedGaussianF_discrepancy_at_two` prove
    $\int_{\mathbb{R}} P_{\mathrm{printed}}(x)\,\mathrm{d}x = 1 / \sqrt{2} \neq 1$ at $n = 2$.
12. **Appendix H Table 4 & lines 1871, 1879**:
    `erratum_appH_table4_discrepancy`, `erratum_appH_line1871_1879_discrepancy_one`, and
    `erratum_appH_line1871_1879_discrepancy_two` witness the Table 4 row `(34)` and `(1243)`
    discrepancies and the missing sign on $\gamma''$ at $n_A = n_B \in \{1, 2\}$.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v4`):
  - Section 3, Eqs. (13)–(14) (lines 339–344).
  - Section 4, Eqs. (31)–(32) (lines 544 & 551).
  - Section 4.1, Eq. (36) (line 640).
  - Section 5, Eqs. (40) & (42) (lines 688 & 699).
  - Section 6, Eqs. (47)–(48) (lines 737 & 744).
  - Appendix D (lines 1432 & 1620), Appendix E (line 1754), Appendix F (line 1771),
    Appendix H Table 4 (lines 1839, 1848) and lines 1871, 1879.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix Kronecker BigOperators

namespace Papers.arxiv_2501_19261

/-! ### Part 1: Printed Source Expressions for Verified Discrepancies -/

/-- The equal-dimension asymptotic approximation printed in Section 4, Eq. (31)
(line 544), omitting $+\frac{864}{x^5} \sum_i \lambda_i^4$. -/
@[nolint defsWithUnderscore]
noncomputable def printedApprox31 (x e s3 s4 : ℝ) : ℝ :=
  1 - (12 * e ^ 2 - 24 * e + 16) / x ^ 2 - 48 * (e - 1) / x ^ 3 -
    36 * (3 * e ^ 2 - 6 * e + 4) / (x ^ 2) ^ 2 - 864 * (e - 1) / x ^ 5 -
    (48 / x ^ 3) * ((6 / x) * s3 - s4)

/-- Definitional unfolding of `printedApprox31`. -/
theorem printedApprox31_def (x e s3 s4 : ℝ) :
    printedApprox31 x e s3 s4 =
      1 - (12 * e ^ 2 - 24 * e + 16) / x ^ 2 - 48 * (e - 1) / x ^ 3 -
        36 * (3 * e ^ 2 - 6 * e + 4) / (x ^ 2) ^ 2 - 864 * (e - 1) / x ^ 5 -
        (48 / x ^ 3) * ((6 / x) * s3 - s4) := by
  rfl

/-- Evaluation of `printedApprox31`. -/
@[simp, grind =]
lemma printedApprox31_apply (x e s3 s4 : ℝ) :
    printedApprox31 x e s3 s4 =
      1 - (12 * e ^ 2 - 24 * e + 16) / x ^ 2 - 48 * (e - 1) / x ^ 3 -
        36 * (3 * e ^ 2 - 6 * e + 4) / (x ^ 2) ^ 2 - 864 * (e - 1) / x ^ 5 -
        (48 / x ^ 3) * ((6 / x) * s3 - s4) := by
  rfl

/-- The asymmetric-dimension asymptotic expansion printed in Section 4, Eq. (32) (line 551),
with $d = d_A d_B$. -/
@[nolint defsWithUnderscore]
noncomputable def printedApprox32 (dA dB e s3 s4 : ℝ) : ℝ :=
  1 - (12 * e ^ 2 - 24 * e + 16) / (dA * dB) - 24 * (e - 1) / (dA * dB * dA) -
    12 * (3 * e ^ 2 - 6 * e + 4) / (dA * dB * dA ^ 2) -
    (24 / (dA * dB * dA)) * ((4 / dA) * s3 - s4)

/-- Definitional unfolding of `printedApprox32`. -/
theorem printedApprox32_def (dA dB e s3 s4 : ℝ) :
    printedApprox32 dA dB e s3 s4 =
      1 - (12 * e ^ 2 - 24 * e + 16) / (dA * dB) - 24 * (e - 1) / (dA * dB * dA) -
        12 * (3 * e ^ 2 - 6 * e + 4) / (dA * dB * dA ^ 2) -
        (24 / (dA * dB * dA)) * ((4 / dA) * s3 - s4) := by
  rfl

/-- Evaluation of `printedApprox32`. -/
@[simp, grind =]
lemma printedApprox32_apply (dA dB e s3 s4 : ℝ) :
    printedApprox32 dA dB e s3 s4 =
      1 - (12 * e ^ 2 - 24 * e + 16) / (dA * dB) - 24 * (e - 1) / (dA * dB * dA) -
        12 * (3 * e ^ 2 - 6 * e + 4) / (dA * dB * dA ^ 2) -
        (24 / (dA * dB * dA)) * ((4 / dA) * s3 - s4) := by
  rfl

/-- The marginal entanglement density formula printed in Section 5, Eq. (40)
(line 688), with prefactor $d_B^2$ in place of $2^{d_B}$. -/
@[nolint defsWithUnderscore]
noncomputable def printedPE2 (dB e : ℝ) : ℝ :=
  dB ^ 2 * e ^ (dB - 2) * Real.sqrt (1 - 2 * e) * Real.Gamma (dB + 1 / 2) /
    (Real.sqrt Real.pi * Real.Gamma (dB - 1))

/-- Definitional unfolding of `printedPE2`. -/
theorem printedPE2_def (dB e : ℝ) :
    printedPE2 dB e =
      dB ^ 2 * e ^ (dB - 2) * Real.sqrt (1 - 2 * e) * Real.Gamma (dB + 1 / 2) /
        (Real.sqrt Real.pi * Real.Gamma (dB - 1)) := by
  rfl

/-- Evaluation of `printedPE2`. -/
@[simp, grind =]
lemma printedPE2_apply (dB e : ℝ) :
    printedPE2 dB e =
      dB ^ 2 * e ^ (dB - 2) * Real.sqrt (1 - 2 * e) * Real.Gamma (dB + 1 / 2) /
        (Real.sqrt Real.pi * Real.Gamma (dB - 1)) := by
  rfl

/-- The centered Gaussian PDF formula printed in Appendix F (line 1771) for $\sigma_n = 1/n$,
with denominator $\sqrt{2 \pi \sigma_n}$ in place of $\sqrt{2 \pi}\,\sigma_n$. -/
@[nolint defsWithUnderscore]
noncomputable def printedGaussianF (n x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * (1 / n) ^ 2)) / Real.sqrt (2 * Real.pi * (1 / n))

/-- Definitional unfolding of `printedGaussianF`. -/
theorem printedGaussianF_def (n x : ℝ) :
    printedGaussianF n x =
      Real.exp (-x ^ 2 / (2 * (1 / n) ^ 2)) / Real.sqrt (2 * Real.pi * (1 / n)) := by
  rfl

/-- Evaluation of `printedGaussianF`. -/
@[simp, grind =]
lemma printedGaussianF_apply (n x : ℝ) :
    printedGaussianF n x =
      Real.exp (-x ^ 2 / (2 * (1 / n) ^ 2)) / Real.sqrt (2 * Real.pi * (1 / n)) := by
  rfl

/-! ### Part 2: Joint Standing-Hypothesis Non-Vacuity Check -/

/-- Joint non-vacuity of all standing assumptions on genuine canonical carriers: pure states on
single-qubit and multi-qubit Hilbert spaces, nontrivial bipartite entanglement and magic, Schmidt
spectra with nonnegative weights summing to $1$, Haar probability measures on unitary groups
and their local products, and correlation parameters $\rho \in (-1, 1)$. -/
theorem errataStandingHypotheses_nonvacuous :
    let ι2 : QubitIdx 2 ↪ QubitIdx 2 := (Equiv.refl (QubitIdx 2)).toEmbedding
    let lamUnif : QubitIdx 2 → ℝ := fun _ ↦ 1 / 4
    let ρSch := schmidtRefState ι2 lamUnif
    IsPureStateMatrix (compBasisState (0 : QubitIdx 1)) ∧
    IsPureStateMatrix (goldenStateProductMatrix 2) ∧
    IsPureStateMatrix entangledMagicWitness ∧
    0 < linearStabilizerEntropy entangledMagicWitness ∧
    (∀ i, 0 ≤ lamUnif i) ∧
    (∑ i, lamUnif i = 1) ∧
    IsPureStateMatrix ρSch ∧
    0 < linearEntanglementEntropy ρSch ∧
    IsProbabilityMeasure (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (1 + 1)) ℂ)) ∧
    IsProbabilityMeasure
      ((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx 2) ℂ)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx 2) ℂ))) ∧
    (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
  refine ⟨isPureStateMatrix_compBasisState 0, isPureStateMatrix_goldenStateProductMatrix 2,
    isPureStateMatrix_entangledMagicWitness, ?_, fun _ ↦ by norm_num, ?_,
    isPureStateMatrix_schmidtRefState _ (fun _ ↦ by norm_num) ?_, ?_,
    inferInstance, inferInstance, ⟨by norm_num, by norm_num⟩⟩
  · rw [linearStabilizerEntropy_entangledMagicWitness]; norm_num
  · simp [Finset.sum_const]
  · simp [Finset.sum_const]
  · rw [linearEntanglementEntropy_schmidtRefState _ (fun _ ↦ by norm_num)]
    simp [Finset.sum_const]; norm_num

/-! ### Part 3: Section 3, Eqs. (13)–(14) Golden-State Product Discrepancies -/

/-- Disproof of Section 3, Eqs. (13)–(14) (lines 339–344) for $n \in \{1, 2, 3, 4\}$: the
$n$-qubit golden product state is a genuine pure state (`IsPureStateMatrix`), yet both the strict
Rényi-2 inequality and the linear stabilizer entropy bound fail. -/
theorem erratum_goldenStateProduct_eq13_eq14_one_to_four {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    IsPureStateMatrix (goldenStateProductMatrix n) ∧
      ¬ (stabilizerRenyi2 (goldenStateProductMatrix n) < Real.log (((2 : ℝ) ^ n + 3) / 4)) ∧
      ¬ (linearStabilizerEntropy (goldenStateProductMatrix n) ≤ 1 - 4 / ((2 : ℝ) ^ n + 3)) := by
  have hn5 : ¬ (5 ≤ n) := by omega
  refine ⟨isPureStateMatrix_goldenStateProductMatrix n, ?_, ?_⟩
  · rw [stabilizerRenyi2_goldenStateProductMatrix, goldenStateProduct_renyi2_lt_haarLower_iff]
    exact hn5
  · rw [linearStabilizerEntropy_goldenStateProductMatrix,
      goldenStateProduct_linearSE_le_haarMean_iff hn1]
    exact hn5

/-- Boundary behavior of Section 3, Eqs. (13)–(14) at $n = 0$: `goldenStateProductMatrix 0` is a
pure state where Eq. (14) holds with equality $0 = 0$, while the strict inequality in Eq. (13)
fails ($0 \not< 0$). -/
theorem erratum_goldenStateProduct_eq13_eq14_zero :
    IsPureStateMatrix (goldenStateProductMatrix 0) ∧
      linearStabilizerEntropy (goldenStateProductMatrix 0) = 0 ∧
      1 - 4 / ((2 : ℝ) ^ 0 + 3) = 0 ∧
      ¬ (stabilizerRenyi2 (goldenStateProductMatrix 0) < Real.log (((2 : ℝ) ^ 0 + 3) / 4)) := by
  refine ⟨isPureStateMatrix_goldenStateProductMatrix 0, ?_, ?_, ?_⟩
  · rw [linearStabilizerEntropy_goldenStateProductMatrix, pow_zero]; norm_num
  · norm_num
  · rw [stabilizerRenyi2_goldenStateProductMatrix, goldenStateProduct_renyi2_lt_haarLower_iff]
    omega

/-! ### Part 4: Section 4, Eqs. (31)–(32) Asymptotic Remainder Discrepancies -/

private lemma exists_two_pow_gt (B : ℝ) (n₀ : ℕ) : ∃ n : ℕ, n₀ ≤ n ∧ B < (2 : ℝ) ^ n := by
  obtain ⟨k, hk⟩ := exists_nat_gt B
  refine ⟨max n₀ k, le_max_left _ _, ?_⟩
  have h1 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (max n₀ k) :=
    pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  linarith

private lemma basisWeight_nonneg (n : ℕ) (i : QubitIdx n) :
    0 ≤ if i = 0 then (1 : ℝ) else 0 := by
  split_ifs <;> norm_num

private lemma sum_basisWeight (n : ℕ) :
    (∑ i : QubitIdx n, if i = 0 then (1 : ℝ) else 0) = 1 := by
  simp

private lemma sum_basisWeight_pow (n k : ℕ) (hk : 1 ≤ k) :
    (∑ i : QubitIdx n, (if i = 0 then (1 : ℝ) else 0) ^ k) = 1 := by
  have hpow : ∀ i : QubitIdx n,
      (if i = 0 then (1 : ℝ) else 0) ^ k = if i = 0 then 1 else 0 := fun i ↦ by
    split_ifs
    · simp
    · exact zero_pow (by omega)
  simp_rw [hpow, sum_basisWeight]

private lemma linearEntanglementEntropy_basisWeight {nA nB : ℕ}
    (ι : QubitIdx nA ↪ QubitIdx nB) :
    linearEntanglementEntropy (schmidtRefState ι (fun i ↦ if i = 0 then 1 else 0)) = 0 := by
  rw [linearEntanglementEntropy_schmidtRefState ι (basisWeight_nonneg nA),
    sum_basisWeight_pow nA 2 (by omega), sub_self]

/-- Disproof of the Section 4, Eq. (31) (line 544) remainder claim:
for every constant $C \in \mathbb{R}$, there exist $m \ge 2$ ($d = 2^{2m}$) and a valid Schmidt
spectrum whose true deviation from `printedApprox31` strictly exceeds $C / d^3$. -/
theorem erratum_approx31_discrepancy :
    ∀ C : ℝ, ∃ (m : ℕ), 2 ≤ m ∧ ∃ (ι : QubitIdx m ↪ QubitIdx m) (lam : QubitIdx m → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
      C / ((2 : ℝ) ^ (2 * m)) ^ 3 <
        |schmidtOrbitAvgM (schmidtRefState ι lam) -
          printedApprox31 ((2 : ℝ) ^ m) (linearEntanglementEntropy (schmidtRefState ι lam))
            (∑ i, lam i ^ 3) (∑ i, lam i ^ 4)| := by
  intro C
  obtain ⟨m, hm2, hm_gt⟩ := exists_two_pow_gt ((C + 65000) / 864) 2
  let ι : QubitIdx m ↪ QubitIdx m := (Equiv.refl (QubitIdx m)).toEmbedding
  let lam : QubitIdx m → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hnonneg : ∀ i, 0 ≤ lam i := basisWeight_nonneg m
  have hsum : ∑ i, lam i = 1 := sum_basisWeight m
  have hs3 : ∑ i, lam i ^ 3 = 1 := sum_basisWeight_pow m 3 (by omega)
  have hs4 : ∑ i, lam i ^ 4 = 1 := sum_basisWeight_pow m 4 (by omega)
  have he : linearEntanglementEntropy (schmidtRefState ι lam) = 0 :=
    linearEntanglementEntropy_basisWeight ι
  refine ⟨m, hm2, ι, lam, hnonneg, hsum, ?_⟩
  set x : ℝ := (2 : ℝ) ^ m
  set d : ℝ := (2 : ℝ) ^ (2 * m)
  have hx_pos : 0 < x := by positivity
  have hd_eq : d = x ^ 2 := by dsimp [d, x]; rw [← pow_mul]; ring_nf
  have h3_eq : (2 : ℝ) ^ (3 * m) = x ^ 3 := by dsimp [x]; rw [← pow_mul, mul_comm]
  have h5_eq : (2 : ℝ) ^ (5 * m) = x ^ 5 := by dsimp [x]; rw [← pow_mul, mul_comm]
  let approxRep :=
    1 - (12 * (linearEntanglementEntropy (schmidtRefState ι lam)) ^ 2 -
      24 * (linearEntanglementEntropy (schmidtRefState ι lam)) + 16) / d -
      48 * (linearEntanglementEntropy (schmidtRefState ι lam) - 1) / (2 : ℝ) ^ (3 * m) -
      36 * (3 * (linearEntanglementEntropy (schmidtRefState ι lam)) ^ 2 -
        6 * (linearEntanglementEntropy (schmidtRefState ι lam)) + 4) / d ^ 2 -
      864 * (linearEntanglementEntropy (schmidtRefState ι lam) - 1) / (2 : ℝ) ^ (5 * m) -
      (48 / (2 : ℝ) ^ (3 * m)) *
        ((6 / x) * (∑ i, lam i ^ 3) - (∑ i, lam i ^ 4)) +
      (864 / (2 : ℝ) ^ (5 * m)) * (∑ i, lam i ^ 4)
  have hrep_le : |schmidtOrbitAvgM (schmidtRefState ι lam) - approxRep| ≤ 65000 / d ^ 3 :=
    abs_schmidtOrbitAvgM_eqDim_sub_approx31Repaired_le hm2 ι hnonneg hsum
  have hgap :
      approxRep - printedApprox31 x (linearEntanglementEntropy (schmidtRefState ι lam))
        (∑ i, lam i ^ 3) (∑ i, lam i ^ 4) = 864 / x ^ 5 := by
    rw [printedApprox31_apply]
    dsimp only [approxRep]
    rw [he, hs3, hs4, hd_eq, h3_eq, h5_eq]
    ring
  have htri := abs_sub_le (approxRep - printedApprox31 x
    (linearEntanglementEntropy (schmidtRefState ι lam)) (∑ i, lam i ^ 3) (∑ i, lam i ^ 4))
    (approxRep - schmidtOrbitAvgM (schmidtRefState ι lam)) 0
  have htri' :
      864 / x ^ 5 - 65000 / x ^ 6 ≤
        |schmidtOrbitAvgM (schmidtRefState ι lam) -
          printedApprox31 x (linearEntanglementEntropy (schmidtRefState ι lam))
            (∑ i, lam i ^ 3) (∑ i, lam i ^ 4)| := by
    have h1 : 864 / x ^ 5 =
        |approxRep - printedApprox31 x (linearEntanglementEntropy (schmidtRefState ι lam))
          (∑ i, lam i ^ 3) (∑ i, lam i ^ 4)| := by
      rw [hgap, abs_of_pos (by positivity)]
    have h2 : |approxRep - schmidtOrbitAvgM (schmidtRefState ι lam)| ≤ 65000 / x ^ 6 := by
      rw [abs_sub_comm]
      simpa [hd_eq, show (x ^ 2) ^ 3 = x ^ 6 by ring] using hrep_le
    have hsub := abs_sub_abs_le_abs_sub
      (approxRep - printedApprox31 x (linearEntanglementEntropy (schmidtRefState ι lam))
        (∑ i, lam i ^ 3) (∑ i, lam i ^ 4))
      (approxRep - schmidtOrbitAvgM (schmidtRefState ι lam))
    rw [show (approxRep - printedApprox31 x (linearEntanglementEntropy (schmidtRefState ι lam))
        (∑ i, lam i ^ 3) (∑ i, lam i ^ 4)) -
        (approxRep - schmidtOrbitAvgM (schmidtRefState ι lam)) =
        schmidtOrbitAvgM (schmidtRefState ι lam) -
          printedApprox31 x (linearEntanglementEntropy (schmidtRefState ι lam))
            (∑ i, lam i ^ 3) (∑ i, lam i ^ 4) by ring] at hsub
    linarith
  have hlt : C / d ^ 3 < 864 / x ^ 5 - 65000 / x ^ 6 := by
    rw [hd_eq, show (x ^ 2) ^ 3 = x ^ 6 by ring,
      show 864 / x ^ 5 - 65000 / x ^ 6 = (864 * x - 65000) / x ^ 6 by
        field_simp [hx_pos.ne']]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    linarith [hm_gt]
  exact lt_of_lt_of_le hlt htri'

/-- Disproof of the Section 4, Eq. (32) (line 551) remainder claim $O(1 / (d^2 d_A^2))$:
for every $C \in \mathbb{R}$, at $n_A = 2$ ($d_A = 4$) and sufficiently large $n_B \ge 2$, a
separable state has true deviation from `printedApprox32` strictly greater than
$C / (d^2 d_A^2)$. -/
theorem erratum_approx32_discrepancy :
    ∀ C : ℝ, ∃ (nB : ℕ), 2 ≤ nB ∧ ∃ (ι : QubitIdx 2 ↪ QubitIdx nB) (lam : QubitIdx 2 → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
      let dA := (2 : ℝ) ^ 2
      let d := dA * (2 : ℝ) ^ nB
      C / (d ^ 2 * dA ^ 2) <
        |schmidtOrbitAvgM (schmidtRefState ι lam) -
          printedApprox32 dA ((2 : ℝ) ^ nB) (linearEntanglementEntropy (schmidtRefState ι lam))
            (∑ i, lam i ^ 3) (∑ i, lam i ^ 4)| := by
  intro C
  obtain ⟨nB, hnB2, hnB_gt⟩ := exists_two_pow_gt (|C| + 1) 2
  let ι : QubitIdx 2 ↪ QubitIdx nB := qubitSplitInj hnB2
  let lam : QubitIdx 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hnonneg : ∀ i, 0 ≤ lam i := basisWeight_nonneg 2
  have hsum : ∑ i, lam i = 1 := sum_basisWeight 2
  have hs3 : ∑ i, lam i ^ 3 = 1 := sum_basisWeight_pow 2 3 (by omega)
  have hs4 : ∑ i, lam i ^ 4 = 1 := sum_basisWeight_pow 2 4 (by omega)
  have he : linearEntanglementEntropy (schmidtRefState ι lam) = 0 :=
    linearEntanglementEntropy_basisWeight ι
  refine ⟨nB, hnB2, ι, lam, hnonneg, hsum, ?_⟩
  dsimp only
  set dB : ℝ := (2 : ℝ) ^ nB
  have hdB4 : 4 ≤ dB := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ nB := pow_le_pow_right₀ (by norm_num) hnB2
  have hdB_pos : 0 < dB := by positivity
  have hM : schmidtOrbitAvgM (schmidtRefState ι lam) = 1 - 16 / (7 * (dB + 3)) := by
    rw [schmidtOrbitAvgM_separable ι 0]
    norm_num [dB]
  have hdiff :
      schmidtOrbitAvgM (schmidtRefState ι lam) -
        printedApprox32 ((2 : ℝ) ^ 2) dB (linearEntanglementEntropy (schmidtRefState ι lam))
          (∑ i, lam i ^ 3) (∑ i, lam i ^ 4) =
        (27 * dB + 273) / (28 * dB * (dB + 3)) := by
    rw [hM, printedApprox32_apply, he, hs3, hs4]
    have hdB0 : dB ≠ 0 := hdB_pos.ne'
    have hdB3 : dB + 3 ≠ 0 := by positivity
    field_simp [hdB0, hdB3]
    ring
  rw [hdiff, abs_of_pos (by positivity)]
  have hC : C ≤ |C| := le_abs_self C
  have hd_eq : ((2 : ℝ) ^ 2 * dB) ^ 2 * ((2 : ℝ) ^ 2) ^ 2 = 256 * dB ^ 2 := by ring
  rw [hd_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : C * (28 * dB * (dB + 3)) ≤ (dB - 1) * (28 * dB * (dB + 3)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (dB - 1) * (28 * dB * (dB + 3)) < (27 * dB + 273) * (256 * dB ^ 2) := by
    nlinarith [sq_nonneg dB]
  exact lt_of_le_of_lt h1 h2

/-! ### Part 5: Section 4.1, Eq. (36) Bhatia–Davis Sign Discrepancy -/

/-- Disproof of Section 4.1, Eq. (36) (line 640): on $1 + 1$ qubits and the separable reference
state $|00\rangle\langle 00|$, $\bar{M}(\boldsymbol{\lambda}) = 9/25 \in (0, 1)$, so
$\bar{M}^2 - \bar{M} = -144/625 < 0 \le \mathrm{Var}_{U_A, U_B}[M_{\mathrm{lin}}]$, refuting the
printed inequality $\mathrm{Var} \le \bar{M}^2 - \bar{M}$. -/
theorem erratum_bhatiaDavis_eq36_discrepancy :
    let ι : QubitIdx 1 ↪ QubitIdx 1 := (Equiv.refl (QubitIdx 1)).toEmbedding
    let lam : QubitIdx 1 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let ρ₀ := schmidtRefState ι lam
    let Mbar := schmidtOrbitAvgM ρ₀
    let var := ProbabilityTheory.variance
      (fun p : Matrix.unitaryGroup (QubitIdx 1) ℂ × Matrix.unitaryGroup (QubitIdx 1) ℂ ↦
        bipartiteStabilizerEntropy 1 1 (bipartiteUnitaryConj p.1 p.2 ρ₀))
      ((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx 1) ℂ)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx 1) ℂ)))
    IsPureStateMatrix ρ₀ ∧ Mbar ^ 2 - Mbar < 0 ∧ 0 ≤ var ∧ ¬ (var ≤ Mbar ^ 2 - Mbar) := by
  intro ι lam ρ₀ Mbar var
  have hnonneg : ∀ i, 0 ≤ lam i := basisWeight_nonneg 1
  have hsum : ∑ i, lam i = 1 := sum_basisWeight 1
  have hρ₀ : IsPureStateMatrix ρ₀ := isPureStateMatrix_schmidtRefState ι hnonneg hsum
  have hMbar : Mbar = 9 / 25 := by
    dsimp only [Mbar, ρ₀, lam]
    rw [schmidtOrbitAvgM_separable ι 0]
    norm_num
  have hneg : Mbar ^ 2 - Mbar < 0 := by rw [hMbar]; norm_num
  have hvar : 0 ≤ var := ProbabilityTheory.variance_nonneg _ _
  exact ⟨hρ₀, hneg, hvar, not_le_of_gt (lt_of_lt_of_le hneg hvar)⟩

/-! ### Part 6: Section 5, Eqs. (40) & (42) $2 \times d_B$ Marginal Density Discrepancies -/

/-- Exact agreement of `printedPE2` with the repaired density `marginalELinPDFTwo` on
$(0, 1/2)$ when $d_B = 2$ or $d_B = 4$ (where $d_B^2 = 2^{d_B}$). -/
theorem printedPE2_eq_marginalELinPDFTwo_at_two_four :
    ∀ e ∈ Ioo (0 : ℝ) (1 / 2),
      printedPE2 2 e = marginalELinPDFTwo 2 e ∧ printedPE2 4 e = marginalELinPDFTwo 4 e := by
  intro e he
  rw [printedPE2_apply, printedPE2_apply, marginalELinPDFTwo_def, marginalELinPDFTwo_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨he.1, he.2⟩ h),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨he.1, he.2⟩ h)]
  have h2 : (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ 2 := by norm_cast
  have h4 : (2 : ℝ) ^ (4 : ℝ) = (4 : ℝ) ^ 2 := by norm_cast
  rw [h2, h4]
  exact ⟨rfl, rfl⟩

/-- Disproof of Section 5, Eq. (40) (line 688) and Eq. (42) (line 699)
at $d_B = 8$ ($3$ qubits on subsystem $B$): `printedPE2 8` integrates to $1/4 \neq 1$ and the
Eq. (42) integral evaluates to $(1 - 4 / (2 \cdot 8 + 3)) / 4 \neq 1 - 4 / (2 \cdot 8 + 3)$. -/
theorem erratum_printedPE2_discrepancy_at_eight :
    (∫ e in Ioo (0 : ℝ) (1 / 2), printedPE2 8 e) = 1 / 4 ∧
    (∫ e in Ioo (0 : ℝ) (1 / 2), printedPE2 8 e) ≠ 1 ∧
    (∫ e in Ioo (0 : ℝ) (1 / 2), conditionalAvgMagicTwo 8 e * printedPE2 8 e) =
      (1 - 4 / (2 * 8 + 3)) / 4 ∧
    (∫ e in Ioo (0 : ℝ) (1 / 2), conditionalAvgMagicTwo 8 e * printedPE2 8 e) ≠
      1 - 4 / (2 * 8 + 3) := by
  have hfun : EqOn (fun e : ℝ ↦ printedPE2 8 e) (fun e : ℝ ↦ (1 / 4 : ℝ) * marginalELinPDFTwo 8 e)
      (Ioo 0 (1 / 2)) := by
    intro e he
    dsimp only
    rw [printedPE2_apply, marginalELinPDFTwo_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨he.1, he.2⟩ h)]
    have h28 : (2 : ℝ) ^ (8 : ℝ) = 256 := by norm_cast
    rw [h28]
    ring
  have hmul :
      EqOn (fun e : ℝ ↦ conditionalAvgMagicTwo 8 e * printedPE2 8 e)
        (fun e : ℝ ↦ (1 / 4 : ℝ) * (conditionalAvgMagicTwo 8 e * marginalELinPDFTwo 8 e))
        (Ioo 0 (1 / 2)) := fun e he ↦ by
    dsimp only
    have he' : printedPE2 8 e = (1 / 4 : ℝ) * marginalELinPDFTwo 8 e := hfun he
    rw [he']
    ring
  have hint1 : (∫ e in Ioo (0 : ℝ) (1 / 2), printedPE2 8 e) = 1 / 4 := by
    rw [setIntegral_congr_fun measurableSet_Ioo hfun, integral_const_mul,
      integral_Ioo_marginalELinPDFTwo_eq_one (by norm_num), mul_one]
  have hint2 :
      (∫ e in Ioo (0 : ℝ) (1 / 2), conditionalAvgMagicTwo 8 e * printedPE2 8 e) =
        (1 - 4 / (2 * 8 + 3)) / 4 := by
    rw [setIntegral_congr_fun measurableSet_Ioo hmul, integral_const_mul,
      integral_conditionalAvgMagicTwo_mul_marginalELinPDFTwo (by norm_num)]
    ring
  refine ⟨hint1, ?_, hint2, ?_⟩
  · rw [hint1]; norm_num
  · rw [hint2]; norm_num

/-! ### Part 7: Section 6, Eqs. (47)–(48) Anti-Flatness and $\delta$-Order Discrepancies -/

/-- Disproof of the second equality in Section 6, Eq. (47) (line 737), which
drops the coefficient $\mu$: at $n_A = n_B = 2$ ($d_A = d_B = 4$) and on a separable pure state,
$\mu = 192 / 49 \neq 1$ and $\bar{M} \neq \delta \mathcal{F}_A + G(e) + \sum_i \lambda_i^4$. -/
theorem erratum_antiFlatness_eq47_discrepancy :
    let ι : QubitIdx 2 ↪ QubitIdx 2 := (Equiv.refl (QubitIdx 2)).toEmbedding
    let lam : QubitIdx 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let ρ₀ := schmidtRefState ι lam
    IsPureStateMatrix ρ₀ ∧
      schmidtMu 4 4 ≠ 1 ∧
      schmidtOrbitAvgM ρ₀ ≠
        schmidtDelta 4 4 * antiFlatness ρ₀ +
          universalEntanglementG 4 4 (linearEntanglementEntropy ρ₀) + ∑ i, lam i ^ 4 := by
  intro ι lam ρ₀
  have hnonneg : ∀ i, 0 ≤ lam i := basisWeight_nonneg 2
  have hsum : ∑ i, lam i = 1 := sum_basisWeight 2
  have hs4 : ∑ i, lam i ^ 4 = 1 := sum_basisWeight_pow 2 4 (by omega)
  have hρ₀ : IsPureStateMatrix ρ₀ := isPureStateMatrix_schmidtRefState ι hnonneg hsum
  have hmu : schmidtMu 4 4 = 192 / 49 := by rw [schmidtMu_def]; norm_num
  have hmu_ne : schmidtMu 4 4 ≠ 1 := by rw [hmu]; norm_num
  have hrew := schmidtOrbitAvgM_eq_antiFlatness_rewrite ι hnonneg hsum
  norm_num at hrew
  refine ⟨hρ₀, hmu_ne, ?_⟩
  rw [hrew, hs4]
  intro heq
  have : schmidtMu 4 4 = 1 := by linarith
  exact hmu_ne this

/-- Disproof of the Section 6, Eq. (48) (line 744) claim $\delta = O(1 / d^2)$ in the general
bipartite regime: for fixed $n_A = 2$ ($d_A = 4$), $|\delta| = \Theta(1 / d)$ beats $C / d^2$ for
every $C \in \mathbb{R}$ as $n_B \to \infty$. -/
theorem erratum_schmidtDelta_asymptotic_discrepancy :
    ∀ C : ℝ, ∃ nB : ℕ, 2 ≤ nB ∧
      let dA : ℝ := (2 : ℝ) ^ 2
      let dB : ℝ := (2 : ℝ) ^ nB
      C / (dA * dB) ^ 2 < |schmidtDelta dA dB| := by
  intro C
  obtain ⟨nB, hnB2, hnB_gt⟩ := exists_two_pow_gt (|C| + 1) 2
  refine ⟨nB, hnB2, ?_⟩
  dsimp only
  set dB : ℝ := (2 : ℝ) ^ nB
  have hdB4 : 4 ≤ dB := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ nB := pow_le_pow_right₀ (by norm_num) hnB2
  have hdB_pos : 0 < dB := by positivity
  have hB9_pos : 0 < dB ^ 2 - 9 := by nlinarith
  have hnum_pos : 0 < 96 * ((4 : ℝ) ^ 2 + 4 * dB + dB ^ 2 - 9) := by nlinarith
  have hden_pos : 0 < (4 : ℝ) * (4 ^ 2 - 9) * dB * (dB ^ 2 - 9) := by positivity
  rw [schmidtDelta_def, show (2 : ℝ) ^ 2 = 4 by norm_num, abs_neg,
    abs_of_pos (div_pos hnum_pos hden_pos)]
  have hC : C ≤ |C| := le_abs_self C
  have h1 : C * (4 * ((4 : ℝ) ^ 2 - 9) * dB * (dB ^ 2 - 9)) ≤
      (dB - 1) * (28 * dB * (dB ^ 2 - 9)) := by
    have h28 : (4 : ℝ) * (4 ^ 2 - 9) * dB * (dB ^ 2 - 9) = 28 * dB * (dB ^ 2 - 9) := by ring
    rw [h28]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (dB - 1) * (28 * dB * (dB ^ 2 - 9)) <
      96 * ((4 : ℝ) ^ 2 + 4 * dB + dB ^ 2 - 9) * (4 * dB) ^ 2 := by
    nlinarith [sq_nonneg dB]
  rw [div_lt_div_iff₀ (by positivity) hden_pos]
  exact lt_of_le_of_lt h1 h2

/-! ### Part 8: Appendix D (lines 1432 & 1620) & Appendix E (line 1754) Factor Discrepancies -/

/-- Disproof of the Appendix D (lines 1432 & 1620) 8-copy formulas omitting $1/d^2$: at $n = 1$
($d = 2$) on $|0\rangle\langle 0|$, the exact Haar expectation is $17/105$, whereas both printed
expressions evaluate to $68/105 \neq 17/105$. -/
theorem erratum_appD_eightCopy_discrepancy :
    let ρ₀ : Matrix (QubitIdx 1) (QubitIdx 1) ℂ := compBasisState 0
    let dR : ℝ := (2 : ℝ) ^ 1
    let dC : ℂ := (2 : ℂ) ^ 1
    IsPureStateMatrix ρ₀ ∧
      (∫ U : Matrix.unitaryGroup (QubitIdx 1) ℂ,
        ((pauliQ 1 * (unitaryConj U ρ₀).kroneckerPower (Fin 4)).trace.re) ^ 2
          ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx 1) ℂ)) = 17 / 105 ∧
      ((dC ^ 2 * ∏ i ∈ Finset.range 8, (dC + i))⁻¹ *
        ∑ π : Equiv.Perm (Fin 8), ∑ P : PauliLabel 1, ∑ P' : PauliLabel 1,
          (Matrix.piKronecker (fun i : Fin 8 ↦
            if i.1 < 4 then pauliString P else pauliString P') *
            permOp (QubitIdx 1) π).trace) = (68 / 105 : ℂ) ∧
      16 * (dR ^ 2 + 15 * dR + 68) /
        ((dR + 3) * (dR + 5) * (dR + 6) * (dR + 7)) = 68 / 105 ∧
      (68 / 105 : ℝ) ≠ 17 / 105 := by
  intro ρ₀ dR dC
  have hρ₀ : IsPureStateMatrix ρ₀ := isPureStateMatrix_compBasisState 0
  have htrue :
      (∫ U : Matrix.unitaryGroup (QubitIdx 1) ℂ,
        ((pauliQ 1 * (unitaryConj U ρ₀).kroneckerPower (Fin 4)).trace.re) ^ 2
          ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx 1) ℂ)) = 17 / 105 := by
    rw [haarIntegral_trace_pauliQ_mul_pauliQ 1 hρ₀]
    norm_num
  have hcomm :
      (∑ π : Equiv.Perm (Fin 8), ∑ P : PauliLabel 1, ∑ P' : PauliLabel 1,
        (Matrix.piKronecker (fun i : Fin 8 ↦
          if i.1 < 4 then pauliString P else pauliString P') *
          permOp (QubitIdx 1) π).trace) =
      ∑ π : Equiv.Perm (Fin 8), ∑ P : PauliLabel 1, ∑ P' : PauliLabel 1,
        (permOp (QubitIdx 1) π *
          Matrix.piKronecker (fun i : Fin 8 ↦
            if i.1 < 4 then pauliString P else pauliString P')).trace := by
    refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun P _ ↦
      Finset.sum_congr rfl fun P' _ ↦ Matrix.trace_mul_comm _ _
  have h1432 :
      ((dC ^ 2 * ∏ i ∈ Finset.range 8, (dC + i))⁻¹ *
        ∑ π : Equiv.Perm (Fin 8), ∑ P : PauliLabel 1, ∑ P' : PauliLabel 1,
          (Matrix.piKronecker (fun i : Fin 8 ↦
            if i.1 < 4 then pauliString P else pauliString P') *
            permOp (QubitIdx 1) π).trace) = (68 / 105 : ℂ) := by
    rw [hcomm, sum_trace_permOp_mul_pauliQ_pair 1]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, dC]
    norm_num
  have h1620 :
      16 * (dR ^ 2 + 15 * dR + 68) /
        ((dR + 3) * (dR + 5) * (dR + 6) * (dR + 7)) = 68 / 105 := by
    dsimp [dR]; norm_num
  exact ⟨hρ₀, htrue, h1432, h1620, by norm_num⟩

/-- Disproof of the Appendix E (line 1754) denominator $d_A^4 d_B^3$: at $n_A = n_B = 1$
($d_A = d_B = 2$) on $|0\rangle\langle 0|$, the true real part of the 6-copy Haar expectation is
$4/35$, whereas the printed formula evaluates to $1/280 \neq 4/35$. -/
theorem erratum_appE_sixCopy_discrepancy :
    let ρ₀ : Matrix (QubitIdx (1 + 1)) (QubitIdx (1 + 1)) ℂ := compBasisState 0
    let dA : ℝ := (2 : ℝ) ^ 1
    let dB : ℝ := (2 : ℝ) ^ 1
    IsPureStateMatrix ρ₀ ∧
      (∫ U : Matrix.unitaryGroup (QubitIdx (1 + 1)) ℂ,
        (((unitaryConj U ρ₀).reindex (qubitSplitEquiv 1 1)
          (qubitSplitEquiv 1 1)).partialTraceRight ^ 2).trace *
          (pauliQ (1 + 1) * (unitaryConj U ρ₀).kroneckerPower (Fin 4)).trace
          ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (1 + 1)) ℂ)).re = 4 / 35 ∧
      4 * (dA + dB) / (dA ^ 4 * dB ^ 3 * (dA * dB + 1) * (dA * dB + 3)) = 1 / 280 ∧
      (1 / 280 : ℝ) ≠ 4 / 35 := by
  intro ρ₀ dA dB
  have hρ₀ : IsPureStateMatrix ρ₀ := isPureStateMatrix_compBasisState 0
  have hC := haarIntegral_partialTraceRight_sq_trace_mul_trace_pauliQ 1 1 hρ₀
  have hre :
      (∫ U : Matrix.unitaryGroup (QubitIdx (1 + 1)) ℂ,
        (((unitaryConj U ρ₀).reindex (qubitSplitEquiv 1 1)
          (qubitSplitEquiv 1 1)).partialTraceRight ^ 2).trace *
          (pauliQ (1 + 1) * (unitaryConj U ρ₀).kroneckerPower (Fin 4)).trace
          ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (1 + 1)) ℂ)).re = 4 / 35 := by
    have hr := congrArg Complex.re hC
    rw [hr]
    norm_num
  have hpr : 4 * (dA + dB) / (dA ^ 4 * dB ^ 3 * (dA * dB + 1) * (dA * dB + 3)) = 1 / 280 := by
    dsimp [dA, dB]; norm_num
  exact ⟨hρ₀, hre, hpr, by norm_num⟩

/-! ### Part 9: Appendix F (line 1771) Gaussian Normalization Discrepancy -/

/-- Disproof of the Appendix F (line 1771) Gaussian PDF normalization: at $n = 2$
($\sigma_2 = 1/2$), the printed density integrates over $\mathbb{R}$ to $1 / \sqrt{2} \neq 1$. -/
theorem erratum_printedGaussianF_discrepancy_at_two :
    (∫ x : ℝ, printedGaussianF 2 x) = 1 / Real.sqrt 2 ∧
      (∫ x : ℝ, printedGaussianF 2 x) ≠ 1 := by
  let v : NNReal := NNReal.mk ((1 / (2 : ℝ)) ^ 2) (sq_nonneg _)
  have hv_ne : v ≠ 0 := by
    intro h
    have hcoe : ((v : ℝ)) = 0 := congrArg (fun u : NNReal ↦ (u : ℝ)) h
    norm_num [v] at hcoe
  have hfun : ∀ x : ℝ, printedGaussianF 2 x = (1 / Real.sqrt 2) * gaussianPDFReal 0 v x := by
    intro x
    rw [printedGaussianF_apply]
    have hpdf := gaussianPDFReal_shrinking_eq (n := 2) (by norm_num) x
    change gaussianPDFReal 0 v x = _ at hpdf
    rw [hpdf]
    have hsqrt_half : Real.sqrt (2 * Real.pi * (1 / 2)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (1 / 2) :=
      Real.sqrt_mul (by positivity) (1 / 2)
    have hinv_sqrt : Real.sqrt (1 / 2) = 1 / Real.sqrt 2 := by
      rw [one_div, Real.sqrt_inv, one_div]
    have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hsqrt_half, hinv_sqrt]
    norm_num
    field_simp [hpi_ne, h2_ne]
    rw [Real.sq_sqrt (by norm_num)]
  have hint : (∫ x : ℝ, printedGaussianF 2 x) = 1 / Real.sqrt 2 := by
    simp_rw [hfun]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv_ne, mul_one]
  refine ⟨hint, ?_⟩
  rw [hint]
  intro h1
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) ^ 2 := by rw [h1]
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-! ### Part 10: Appendix H Table 4 & Line 1871 / 1879 Discrepancies -/

/-- Explicit counterexamples for Appendix H Table 4 (lines 1839 & 1848):
row `(34)` evaluates to $1 \neq 0$ on $|0001\rangle\langle 0010|$, and row `(1243)` evaluates to
$\mathrm{Tr}(T_{(1243)} Q) = 2 \neq 1$ at $n = 1$ ($d = 2$). -/
theorem erratum_appH_table4_discrepancy :
    (permOp (Fin 2) c[2, 3] * Matrix.piKronecker
      (fun r : Fin 4 ↦ Matrix.single (![(0 : Fin 2), 0, 0, 1] r)
        (![(0 : Fin 2), 0, 1, 0] r) (1 : ℂ))).trace = 1 ∧
    (1 : ℂ) ≠ 0 ∧
    (permOp (QubitIdx 1) c[0, 1, 3, 2] * pauliQ 1).trace = 2 ∧
    (2 : ℂ) ≠ 1 := by
  exact ⟨erratum_table4_discrepancies.1, one_ne_zero, erratum_table4_discrepancies.2,
    by norm_num⟩

private lemma appH_separable_ne {n : ℕ}
    (hn_pos : 0 < schmidtGamma'' ((2 : ℝ) ^ n) ((2 : ℝ) ^ n)) :
    let ι : QubitIdx n ↪ QubitIdx n := (Equiv.refl (QubitIdx n)).toEmbedding
    let lam : QubitIdx n → ℝ := fun i ↦ if i = 0 then 1 else 0
    let d : ℝ := (2 : ℝ) ^ n
    schmidtOrbitAvgM (schmidtRefState ι lam) ≠
      schmidtAlpha'' d d + schmidtBeta'' d d * (∑ i, lam i ^ 2) +
        schmidtGamma'' d d * (∑ i, lam i ^ 2) ^ 2 +
        schmidtDelta d d * (∑ i, lam i ^ 3) + schmidtMu d d * (∑ i, lam i ^ 4) := by
  intro ι lam d
  rw [schmidtOrbitAvgM_schmidtRef_appH ι (basisWeight_nonneg n) (sum_basisWeight n),
    sum_basisWeight_pow n 2 (by omega), one_pow, mul_one]
  intro heq
  linarith

/-- Disproof of the Appendix H line 1871 / line 1879 formula (which prints $+\gamma''$ instead
of $-\gamma''$) at $n_A = n_B = 1$ ($d_A = d_B = 2$): $\gamma''(2, 2) = 102/25 > 0$, so the
printed expression differs strictly from $\bar{M}(\rho_0)$ on the separable state $|00\rangle$. -/
theorem erratum_appH_line1871_1879_discrepancy_one :
    let ι : QubitIdx 1 ↪ QubitIdx 1 := (Equiv.refl (QubitIdx 1)).toEmbedding
    let lam : QubitIdx 1 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let ρ₀ := schmidtRefState ι lam
    let d : ℝ := (2 : ℝ) ^ 1
    IsPureStateMatrix ρ₀ ∧
      0 < schmidtGamma'' d d ∧
      schmidtOrbitAvgM ρ₀ ≠
        schmidtAlpha'' d d + schmidtBeta'' d d * (∑ i, lam i ^ 2) +
          schmidtGamma'' d d * (∑ i, lam i ^ 2) ^ 2 +
          schmidtDelta d d * (∑ i, lam i ^ 3) +
          schmidtMu d d * (∑ i, lam i ^ 4) := by
  have hpos : 0 < schmidtGamma'' ((2 : ℝ) ^ 1) ((2 : ℝ) ^ 1) := by
    rw [schmidtGamma''_def]; norm_num
  exact ⟨isPureStateMatrix_schmidtRefState _ (basisWeight_nonneg 1) (sum_basisWeight 1),
    hpos, appH_separable_ne hpos⟩

/-- Disproof of the Appendix H line 1871 / line 1879 formula (which prints $+\gamma''$ instead
of $-\gamma''$) at $n_A = n_B = 2$ ($d_A = d_B = 4$): $\gamma''(4, 4) = 249/98 > 0$, so the
printed expression differs strictly from $\bar{M}(\rho_0)$ on a separable $2 + 2$-qubit state. -/
theorem erratum_appH_line1871_1879_discrepancy_two :
    let ι : QubitIdx 2 ↪ QubitIdx 2 := (Equiv.refl (QubitIdx 2)).toEmbedding
    let lam : QubitIdx 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let ρ₀ := schmidtRefState ι lam
    let d : ℝ := (2 : ℝ) ^ 2
    IsPureStateMatrix ρ₀ ∧
      0 < schmidtGamma'' d d ∧
      schmidtOrbitAvgM ρ₀ ≠
        schmidtAlpha'' d d + schmidtBeta'' d d * (∑ i, lam i ^ 2) +
          schmidtGamma'' d d * (∑ i, lam i ^ 2) ^ 2 +
          schmidtDelta d d * (∑ i, lam i ^ 3) +
          schmidtMu d d * (∑ i, lam i ^ 4) := by
  have hpos : 0 < schmidtGamma'' ((2 : ℝ) ^ 2) ((2 : ℝ) ^ 2) := by
    rw [schmidtGamma''_def]; norm_num
  exact ⟨isPureStateMatrix_schmidtRefState _ (basisWeight_nonneg 2) (sum_basisWeight 2),
    hpos, appH_separable_ne hpos⟩

end Papers.arxiv_2501_19261
