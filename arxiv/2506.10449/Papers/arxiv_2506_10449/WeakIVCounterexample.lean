module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezequiel Smucler, Ludovico Lanni, David
   Masip, "A note on the properties of the confidence set for the local average treatment effect
   obtained by inverting the score test", arXiv:2506.10449v1, https://arxiv.org/abs/2506.10449v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10449.Basic
public import Papers.arxiv_2506_10449.WeakIVAsymptotics
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Weak-IV Asymptotic Distribution Counterexample and Non-Vacuity Witness

This module constructs explicit weak-instrument sequences of probability laws on `Obs Bool`
(`𝒳 = Bool`) satisfying **Condition 1** (lines 243–250) of Ezequiel Smucler,
Ludovico Lanni, and David Masip, *"A note on the properties of the confidence set for the local
obtained by inverting the score test"* (`arXiv:2506.10449`), and proves full disproofs
(`not_unamended_lemma2_weakIV` and `not_unamended_theorem2_weakIV`) of the unamended asymptotic
formulas in **Lemma 2** (line 539) and **Theorem 2** (Equation (7), line 282) under all standing
hypotheses.

## Main declarations

* `Papers.arxiv_2506_10449.weakIVWitnessSigma`,
  `Papers.arxiv_2506_10449.weakIVWitnessSigma_posDef`,
  `Papers.arxiv_2506_10449.weakIVWitnessMeasure`,
  `Papers.arxiv_2506_10449.weakIVWitnessMeasure_properties`: 4-point probability measures
  `(P_n)_{n ≥ 4}` on `Obs Bool` with `c_a = c_b = 1` and exact covariance matrix `!![1, 1; 1, 2]`.
* `Papers.arxiv_2506_10449.unamended_vs_repaired_weakIV_law_ne`,
  `Papers.arxiv_2506_10449.unamended_vs_repaired_lemma2_law_ne`: proofs that under
  $\mathcal{N}(0, \Sigma_{ab})$ (`weakIVWitnessSigma`), the repaired and unamended limit laws
  differ on `(0, ∞)`.
* `Papers.arxiv_2506_10449.weakIVTrueSigma`,
  `Papers.arxiv_2506_10449.weakIVTrueMeasure`,
  `Papers.arxiv_2506_10449.weakIVTrueMeasure_weakIVCondition`: 8-point discrete probability
  sequence `(P_n)_{n ≥ 1}` on `Obs Bool` with `Z ~ Ber(1/2)`, `A | Z ~ Ber(p_Z(n))`,
  `Y = A + W` (`W ∈ {-1, 1}`), satisfying **both** `IsTrueNuisance` and `WeakIVCondition` (with
  `c_a = c_b = 1/2`, `c = 7`, `SigmaAb = !![1, 1; 1, 5]`) for all `n ≥ 1`.
* `Papers.arxiv_2506_10449.not_unamended_lemma2_weakIV`,
  `Papers.arxiv_2506_10449.not_unamended_theorem2_weakIV`: full disproofs under all standing
  hypotheses (`IsTrueNuisance`, `WeakIVCondition`, `iIndepFun`, `IdentDistrib`, `HasLaw`,
  and `WeakIVNuisanceCondition` for Theorem 2) showing that the empirical sequences fail to converge
  in distribution to the unamended Lemma 2 and Theorem 2 limiting formulas.

## Source correspondence

* `scoreconfidence.tex` (`arXiv:2506.10449`, Section 5 and
  Appendix):
  * **Condition 1** (lines 243–250): `weakIVTrueMeasure_weakIVCondition`,
    `weakIVWitnessMeasure_properties`.
  * **Condition 2** (lines 259–264): `not_unamended_theorem2_weakIV`.
  * **Lemma 2** (line 539): `not_unamended_lemma2_weakIV`,
    `unamended_vs_repaired_lemma2_law_ne`.
  * **Theorem 2** (Equation (7), line 282):
    `not_unamended_theorem2_weakIV`, `unamended_vs_repaired_weakIV_law_ne`.

## Formalization Notes

In `scoreconfidence.tex` (`arXiv:2506.10449`), the algebraic
rearrangement in Lemma 2 (lines 548–563) and Theorem 2 (lines 596–638) writes
$E_{P_n}\psi_{a,\eta_{P_n}} - \mathbb{P}_n\psi_{a,\eta_{P_n}} =
c_a/\sqrt{n} - \mathbb{P}_n\psi_{a,\eta_{P_n}}$
with the opposite sign for the centered fluctuation
$\sqrt{n}(\mathbb{P}_n\psi_{a,\eta_{P_n}} - E_{P_n}\psi_{a,\eta_{P_n}}) \Rightarrow N_a$,
yielding $(N_b + c_b)/(c_a - N_a) - c_b/c_a$ in Lemma 2 (line 539) and
$(c_a N_b + c_b N_a)/(c_a^2 - c_a N_a)$ in **Theorem 2** (Equation (7), line 282)
instead of $(N_b + c_b)/(c_a + N_a) - c_b/c_a$ and $(c_a N_b - c_b N_a)/(c_a^2 + c_a N_a)$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2506_10449

/-! ### 1. Positive Definite Covariance Matrix and Explicit Weak-IV Sequence on `Obs Bool` -/

section WeakIVWitnessModel

/-- Target weak-IV asymptotic covariance matrix
$\Sigma_{ab} = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$. -/
def weakIVWitnessSigma : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 2]

/-- Definitional equality for `weakIVWitnessSigma`. -/
@[grind =]
theorem weakIVWitnessSigma_def : weakIVWitnessSigma = !![1, 1; 1, 2] := by rfl

/-- `weakIVWitnessSigma` is symmetric positive definite (`det = 1 > 0`, `tr = 3 > 0`). -/
theorem weakIVWitnessSigma_posDef : weakIVWitnessSigma.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have hquad : star x ⬝ᵥ weakIVWitnessSigma.mulVec x = (x 0 + x 1) ^ 2 + x 1 ^ 2 := by
      simp [weakIVWitnessSigma_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro hx0
        apply hx
        ext i
        fin_cases i <;> simp [hx0, hx1]
      have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
      nlinarith
    · have hsq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
      nlinarith [sq_nonneg (x 0 + x 1)]

/-- Point-mass weight $w_0(n) = \frac{1}{8}(1 + n^{-1/2})^2$ for `(1, true, true, false)`. -/
noncomputable def weakIVWitnessWeight0 (n : ℕ) : ℝ := (1 / 8 : ℝ) * (1 + (Real.sqrt n)⁻¹) ^ 2

/-- Definitional equality for `weakIVWitnessWeight0`. -/
theorem weakIVWitnessWeight0_def (n : ℕ) :
    weakIVWitnessWeight0 n = (1 / 8 : ℝ) * (1 + (Real.sqrt n)⁻¹) ^ 2 := by rfl

/-- Point-mass weight $w_1(n) = \frac{3}{8} - \frac{1}{8n}$ shared by the two untreated atoms. -/
noncomputable def weakIVWitnessWeight1 (n : ℕ) : ℝ := (3 / 8 : ℝ) - (8 * (n : ℝ))⁻¹

/-- Definitional equality for `weakIVWitnessWeight1`. -/
theorem weakIVWitnessWeight1_def (n : ℕ) :
    weakIVWitnessWeight1 n = (3 / 8 : ℝ) - (8 * (n : ℝ))⁻¹ := by rfl

/-- Point-mass weight $w_2(n) = \frac{1}{8}(1 - n^{-1/2})^2$ for `(1, true, false, false)`. -/
noncomputable def weakIVWitnessWeight2 (n : ℕ) : ℝ := (1 / 8 : ℝ) * (1 - (Real.sqrt n)⁻¹) ^ 2

/-- Definitional equality for `weakIVWitnessWeight2`. -/
theorem weakIVWitnessWeight2_def (n : ℕ) :
    weakIVWitnessWeight2 n = (1 / 8 : ℝ) * (1 - (Real.sqrt n)⁻¹) ^ 2 := by rfl

/-- Untreated-arm outcome amplitude $b(n) = \sqrt{n / (3n - 1)}$. -/
noncomputable def weakIVWitnessOutcome1 (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) / (3 * (n : ℝ) - 1))

/-- Definitional equality for `weakIVWitnessOutcome1`. -/
theorem weakIVWitnessOutcome1_def (n : ℕ) :
    weakIVWitnessOutcome1 n = Real.sqrt ((n : ℝ) / (3 * (n : ℝ) - 1)) := by rfl

/-- Constant propensity score $m_n(z, x) = 1/2$ for the weak-IV witness sequence. -/
noncomputable def weakIVWitnessPropensity : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2

/-- Definitional equality for `weakIVWitnessPropensity`. -/
theorem weakIVWitnessPropensity_def :
    weakIVWitnessPropensity = fun (_ : Bool) (_ : Bool) ↦ (1 / 2 : ℝ) := by rfl

/-- Pointwise evaluation of `weakIVWitnessPropensity`. -/
@[simp, grind =]
theorem weakIVWitnessPropensity_apply (z x : Bool) :
    weakIVWitnessPropensity z x = 1 / 2 := by rfl

/-- Zero treatment regression nuisance $r_n(z, x) = 0$ for the weak-IV witness sequence. -/
def weakIVWitnessTreatmentMean : Bool → Bool → ℝ := fun _ _ ↦ 0

/-- Definitional equality for `weakIVWitnessTreatmentMean`. -/
theorem weakIVWitnessTreatmentMean_def :
    weakIVWitnessTreatmentMean = fun (_ : Bool) (_ : Bool) ↦ (0 : ℝ) := by rfl

/-- Pointwise evaluation of `weakIVWitnessTreatmentMean`. -/
@[simp, grind =]
theorem weakIVWitnessTreatmentMean_apply (z x : Bool) :
    weakIVWitnessTreatmentMean z x = 0 := by rfl

/-- Zero outcome regression nuisance $g_n(z, x) = 0$ for the weak-IV witness sequence. -/
def weakIVWitnessOutcomeMean : Bool → Bool → ℝ := fun _ _ ↦ 0

/-- Definitional equality for `weakIVWitnessOutcomeMean`. -/
theorem weakIVWitnessOutcomeMean_def :
    weakIVWitnessOutcomeMean = fun (_ : Bool) (_ : Bool) ↦ (0 : ℝ) := by rfl

/-- Pointwise evaluation of `weakIVWitnessOutcomeMean`. -/
@[simp, grind =]
theorem weakIVWitnessOutcomeMean_apply (z x : Bool) :
    weakIVWitnessOutcomeMean z x = 0 := by rfl

/-- Four-point discrete weak-IV law $P_n$ on `Obs Bool` supported on
`(1, true, true, false)`, `(b(n), false, true, false)`, `(1, true, false, false)`, and
`(b(n), false, false, false)`. -/
noncomputable def weakIVWitnessMeasure (n : ℕ) : Measure (Obs Bool) :=
  (ENNReal.ofReal (weakIVWitnessWeight0 n) • Measure.dirac (1, true, true, false) +
    ENNReal.ofReal (weakIVWitnessWeight1 n) •
      Measure.dirac (weakIVWitnessOutcome1 n, false, true, false)) +
  (ENNReal.ofReal (weakIVWitnessWeight2 n) • Measure.dirac (1, true, false, false) +
    ENNReal.ofReal (weakIVWitnessWeight1 n) •
      Measure.dirac (weakIVWitnessOutcome1 n, false, false, false))

/-- Definitional equality for `weakIVWitnessMeasure`. -/
theorem weakIVWitnessMeasure_def (n : ℕ) :
    weakIVWitnessMeasure n =
      (ENNReal.ofReal (weakIVWitnessWeight0 n) • Measure.dirac (1, true, true, false) +
        ENNReal.ofReal (weakIVWitnessWeight1 n) •
          Measure.dirac (weakIVWitnessOutcome1 n, false, true, false)) +
      (ENNReal.ofReal (weakIVWitnessWeight2 n) • Measure.dirac (1, true, false, false) +
        ENNReal.ofReal (weakIVWitnessWeight1 n) •
          Measure.dirac (weakIVWitnessOutcome1 n, false, false, false)) := by rfl

/-- Two-dimensional score vector $(\psi_{a,\eta_n}(O), \psi_{b,\eta_n}(O))$ in
`EuclideanSpace ℝ (Fin 2)` for the weak-IV witness sequence. -/
noncomputable def weakIVWitnessScoreVec (o : Obs Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![psiA weakIVWitnessPropensity weakIVWitnessTreatmentMean o,
    psiB weakIVWitnessPropensity weakIVWitnessOutcomeMean o]

/-- Definitional equality for `weakIVWitnessScoreVec`. -/
theorem weakIVWitnessScoreVec_def (o : Obs Bool) :
    weakIVWitnessScoreVec o =
      WithLp.toLp 2 ![psiA weakIVWitnessPropensity weakIVWitnessTreatmentMean o,
        psiB weakIVWitnessPropensity weakIVWitnessOutcomeMean o] := by rfl

private lemma weakIVWitnessWeight0_nonneg (n : ℕ) : 0 ≤ weakIVWitnessWeight0 n := by
  dsimp [weakIVWitnessWeight0]; positivity

private lemma weakIVWitnessWeight2_nonneg (n : ℕ) : 0 ≤ weakIVWitnessWeight2 n := by
  dsimp [weakIVWitnessWeight2]; positivity

private lemma weakIVWitnessWeight1_pos {n : ℕ} (hn : 4 ≤ n) : 0 < weakIVWitnessWeight1 n := by
  have hn4 : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hinv : (8 * (n : ℝ))⁻¹ ≤ (32 : ℝ)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    linarith
  dsimp [weakIVWitnessWeight1]
  linarith

private lemma weakIVWitnessWeights_sum {n : ℕ} (hn : 4 ≤ n) :
    weakIVWitnessWeight0 n + weakIVWitnessWeight1 n +
      weakIVWitnessWeight2 n + weakIVWitnessWeight1 n = 1 := by
  have hn_pos : (0 : ℝ) < n := by
    have : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  dsimp [weakIVWitnessWeight0, weakIVWitnessWeight1, weakIVWitnessWeight2]
  field_simp [hn_pos.ne', hsqrt_ne]
  nlinarith [hsq]

private lemma isProbabilityMeasure_weakIVWitnessMeasure {n : ℕ} (hn : 4 ≤ n) :
    IsProbabilityMeasure (weakIVWitnessMeasure n) where
  measure_univ := by
    simp only [weakIVWitnessMeasure_def, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (weakIVWitnessWeight0_nonneg n) (weakIVWitnessWeight1_pos hn).le,
      ← ENNReal.ofReal_add (weakIVWitnessWeight2_nonneg n) (weakIVWitnessWeight1_pos hn).le,
      ← ENNReal.ofReal_add
        (add_nonneg (weakIVWitnessWeight0_nonneg n) (weakIVWitnessWeight1_pos hn).le)
        (add_nonneg (weakIVWitnessWeight2_nonneg n) (weakIVWitnessWeight1_pos hn).le),
      ← add_assoc, weakIVWitnessWeights_sum hn, ENNReal.ofReal_one]

private lemma integrable_weakIVWitnessMeasure {n : ℕ} (f : Obs Bool → ℝ) :
    Integrable f (weakIVWitnessMeasure n) := by
  have hd (p : Obs Bool) (w : ℝ) : Integrable f (ENNReal.ofReal w • Measure.dirac p) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [weakIVWitnessMeasure_def]
  exact ((hd _ _).add_measure (hd _ _)).add_measure ((hd _ _).add_measure (hd _ _))

private lemma integral_weakIVWitnessMeasure {n : ℕ} (hn : 4 ≤ n) (f : Obs Bool → ℝ) :
    ∫ o, f o ∂weakIVWitnessMeasure n =
      weakIVWitnessWeight0 n * f (1, true, true, false) +
        weakIVWitnessWeight1 n * f (weakIVWitnessOutcome1 n, false, true, false) +
        weakIVWitnessWeight2 n * f (1, true, false, false) +
        weakIVWitnessWeight1 n * f (weakIVWitnessOutcome1 n, false, false, false) := by
  have hd (p : Obs Bool) (w : ℝ) : Integrable f (ENNReal.ofReal w • Measure.dirac p) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [weakIVWitnessMeasure_def,
    integral_add_measure ((hd _ _).add_measure (hd _ _)) ((hd _ _).add_measure (hd _ _)),
    integral_add_measure (hd _ _) (hd _ _), integral_add_measure (hd _ _) (hd _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (weakIVWitnessWeight0_nonneg n),
    ENNReal.toReal_ofReal (weakIVWitnessWeight1_pos hn).le,
    ENNReal.toReal_ofReal (weakIVWitnessWeight2_nonneg n)]
  ring

private lemma psiA_witness_eval (y : ℝ) (a z x : Bool) :
    psiA weakIVWitnessPropensity weakIVWitnessTreatmentMean (y, a, z, x) =
      (if z then (1 : ℝ) else -1) * (if a then (2 : ℝ) else 0) := by
  cases a <;> cases z <;> norm_num [psiA_apply]

private lemma psiB_witness_eval (y : ℝ) (a z x : Bool) :
    psiB weakIVWitnessPropensity weakIVWitnessOutcomeMean (y, a, z, x) =
      (if z then (2 : ℝ) else -2) * y := by
  cases z <;> norm_num [psiB_apply]

private lemma integral_psiA_weakIVWitnessMeasure {n : ℕ} (hn : 4 ≤ n) :
    ∫ o, psiA weakIVWitnessPropensity weakIVWitnessTreatmentMean o ∂weakIVWitnessMeasure n =
      1 / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [integral_weakIVWitnessMeasure hn]; simp only [psiA_witness_eval, ↓reduceIte]
  dsimp [weakIVWitnessWeight0, weakIVWitnessWeight2]; field_simp [hsqrt_ne]; ring

private lemma integral_psiB_weakIVWitnessMeasure {n : ℕ} (hn : 4 ≤ n) :
    ∫ o, psiB weakIVWitnessPropensity weakIVWitnessOutcomeMean o ∂weakIVWitnessMeasure n =
      1 / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [integral_weakIVWitnessMeasure hn]; simp only [psiB_witness_eval, ↓reduceIte, mul_one]
  dsimp [weakIVWitnessWeight0, weakIVWitnessWeight2]; field_simp [hsqrt_ne]; ring

private lemma measurable_weakIVWitnessScoreVec : Measurable weakIVWitnessScoreVec := by
  have hZ : MeasurableSet {o : Obs Bool | o.2.2.1 = true} :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) (MeasurableSet.singleton true)
  have hT : MeasurableSet {o : Obs Bool | o.2.1 = true} :=
    (measurable_fst.comp measurable_snd) (MeasurableSet.singleton true)
  have hA_meas :
      Measurable (psiA weakIVWitnessPropensity weakIVWitnessTreatmentMean (𝒳 := Bool)) := by
    rw [show psiA weakIVWitnessPropensity weakIVWitnessTreatmentMean (𝒳 := Bool) =
        fun o ↦ (if o.2.2.1 then (1 : ℝ) else -1) * (if o.2.1 then (2 : ℝ) else 0) by
      ext ⟨y, a, z, x⟩; exact psiA_witness_eval y a z x]
    exact (Measurable.ite hZ measurable_const measurable_const).mul
      (Measurable.ite hT measurable_const measurable_const)
  have hB_meas :
      Measurable (psiB weakIVWitnessPropensity weakIVWitnessOutcomeMean (𝒳 := Bool)) := by
    rw [show psiB weakIVWitnessPropensity weakIVWitnessOutcomeMean (𝒳 := Bool) =
        fun o ↦ (if o.2.2.1 then (2 : ℝ) else -2) * o.1 by
      ext ⟨y, a, z, x⟩; exact psiB_witness_eval y a z x]
    exact (Measurable.ite hZ measurable_const measurable_const).mul measurable_fst
  refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact hA_meas
  · exact hB_meas

private lemma covMatrix_weakIVWitnessMeasure {n : ℕ} (hn : 4 ≤ n) :
    TauCeti.covMatrix ((weakIVWitnessMeasure n).map weakIVWitnessScoreVec) =
      weakIVWitnessSigma := by
  let _ := isProbabilityMeasure_weakIVWitnessMeasure hn
  have hn4 : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsqrt_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hb_sq : weakIVWitnessOutcome1 n * weakIVWitnessOutcome1 n = (n : ℝ) / (3 * n - 1) := by
    rw [weakIVWitnessOutcome1_def, ← sq, Real.sq_sqrt (div_nonneg hn_pos.le (by linarith))]
  have h3n_ne : 3 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hLp : MemLp weakIVWitnessScoreVec 2 (weakIVWitnessMeasure n) :=
    (memLp_two_iff_integrable_sq_norm measurable_weakIVWitnessScoreVec.aestronglyMeasurable).mpr
      (integrable_weakIVWitnessMeasure _)
  have hcoord (k : Fin 2) :
      MemLp (fun o : Obs Bool ↦ (weakIVWitnessScoreVec o).ofLp k) 2 (weakIVWitnessMeasure n) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hLp
  have hA_Lp : MemLp (psiA weakIVWitnessPropensity weakIVWitnessTreatmentMean) 2
      (weakIVWitnessMeasure n) := hcoord 0
  have hB_Lp : MemLp (psiB weakIVWitnessPropensity weakIVWitnessOutcomeMean) 2
      (weakIVWitnessMeasure n) := hcoord 1
  ext i j
  rw [ProbabilityTheory.covMatrix_map_apply hLp i j]
  fin_cases i <;> fin_cases j
  · change cov[psiA weakIVWitnessPropensity weakIVWitnessTreatmentMean,
        psiA weakIVWitnessPropensity weakIVWitnessTreatmentMean; weakIVWitnessMeasure n] = 1
    rw [covariance_eq_sub hA_Lp hA_Lp, integral_psiA_weakIVWitnessMeasure hn,
      integral_weakIVWitnessMeasure hn]
    simp only [Pi.mul_apply, psiA_witness_eval, ↓reduceIte]
    dsimp [weakIVWitnessWeight0, weakIVWitnessWeight2]
    field_simp [hn_pos.ne', hsqrt_ne]; nlinarith [hsqrt_sq]
  · change cov[psiA weakIVWitnessPropensity weakIVWitnessTreatmentMean,
        psiB weakIVWitnessPropensity weakIVWitnessOutcomeMean; weakIVWitnessMeasure n] = 1
    rw [covariance_eq_sub hA_Lp hB_Lp, integral_psiA_weakIVWitnessMeasure hn,
      integral_psiB_weakIVWitnessMeasure hn, integral_weakIVWitnessMeasure hn]
    simp only [Pi.mul_apply, psiA_witness_eval, psiB_witness_eval, ↓reduceIte, mul_one]
    dsimp [weakIVWitnessWeight0, weakIVWitnessWeight2]
    field_simp [hn_pos.ne', hsqrt_ne]; nlinarith [hsqrt_sq]
  · change cov[psiB weakIVWitnessPropensity weakIVWitnessOutcomeMean,
        psiA weakIVWitnessPropensity weakIVWitnessTreatmentMean; weakIVWitnessMeasure n] = 1
    rw [covariance_eq_sub hB_Lp hA_Lp, integral_psiA_weakIVWitnessMeasure hn,
      integral_psiB_weakIVWitnessMeasure hn, integral_weakIVWitnessMeasure hn]
    simp only [Pi.mul_apply, psiA_witness_eval, psiB_witness_eval, ↓reduceIte, mul_one]
    dsimp [weakIVWitnessWeight0, weakIVWitnessWeight2]
    field_simp [hn_pos.ne', hsqrt_ne]; nlinarith [hsqrt_sq]
  · change cov[psiB weakIVWitnessPropensity weakIVWitnessOutcomeMean,
        psiB weakIVWitnessPropensity weakIVWitnessOutcomeMean; weakIVWitnessMeasure n] = 2
    rw [covariance_eq_sub hB_Lp hB_Lp, integral_psiB_weakIVWitnessMeasure hn,
      integral_weakIVWitnessMeasure hn]
    simp only [Pi.mul_apply, psiB_witness_eval, Bool.false_eq_true, ↓reduceIte, mul_one]
    have hw1 : weakIVWitnessWeight1 n *
          ((2 * weakIVWitnessOutcome1 n) * (2 * weakIVWitnessOutcome1 n)) +
        weakIVWitnessWeight1 n *
          ((-2 * weakIVWitnessOutcome1 n) * (-2 * weakIVWitnessOutcome1 n)) = 1 := by
      have h8 : weakIVWitnessWeight1 n * ((2 * weakIVWitnessOutcome1 n) *
            (2 * weakIVWitnessOutcome1 n)) +
          weakIVWitnessWeight1 n * ((-2 * weakIVWitnessOutcome1 n) *
            (-2 * weakIVWitnessOutcome1 n)) =
          8 * weakIVWitnessWeight1 n * (weakIVWitnessOutcome1 n * weakIVWitnessOutcome1 n) := by
        ring
      rw [h8, hb_sq]; dsimp [weakIVWitnessWeight1]; field_simp [hn_pos.ne', h3n_ne]
    have hw02 : weakIVWitnessWeight0 n * (2 * 2) + weakIVWitnessWeight2 n * (-2 * -2) =
        1 + (n : ℝ)⁻¹ := by
      dsimp [weakIVWitnessWeight0, weakIVWitnessWeight2]
      field_simp [hn_pos.ne', hsqrt_ne]; nlinarith [hsqrt_sq]
    linarith [hw1, hw02, show (weakIVWitnessWeight0 n * (2 * 2) +
      weakIVWitnessWeight1 n * ((2 * weakIVWitnessOutcome1 n) * (2 * weakIVWitnessOutcome1 n)) +
      weakIVWitnessWeight2 n * (-2 * -2) + weakIVWitnessWeight1 n *
        ((-2 * weakIVWitnessOutcome1 n) * (-2 * weakIVWitnessOutcome1 n)) -
      1 / Real.sqrt n * (1 / Real.sqrt n)) =
      (weakIVWitnessWeight0 n * (2 * 2) + weakIVWitnessWeight2 n * (-2 * -2)) +
      (weakIVWitnessWeight1 n * ((2 * weakIVWitnessOutcome1 n) * (2 * weakIVWitnessOutcome1 n)) +
        weakIVWitnessWeight1 n *
          ((-2 * weakIVWitnessOutcome1 n) * (-2 * weakIVWitnessOutcome1 n))) -
      (1 / Real.sqrt n) ^ 2 by ring,
      show (1 / Real.sqrt n) ^ 2 = (n : ℝ)⁻¹ by rw [div_pow, one_pow, hsqrt_sq, one_div]]

private lemma abs_psiA_weakIVWitnessMeasure_le (o : Obs Bool) :
    |psiA weakIVWitnessPropensity weakIVWitnessTreatmentMean o| ≤ 4 := by
  rcases o with ⟨y, a, z, x⟩
  rw [psiA_witness_eval]
  cases a <;> cases z <;> norm_num

private lemma ae_abs_psiB_weakIVWitnessMeasure_le {n : ℕ} (hn : 4 ≤ n) :
    ∀ᵐ o ∂weakIVWitnessMeasure n,
      |psiB weakIVWitnessPropensity weakIVWitnessOutcomeMean o| ≤ 4 := by
  have hn4 : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hb_nonneg : 0 ≤ weakIVWitnessOutcome1 n := Real.sqrt_nonneg _
  have hb_le_one : weakIVWitnessOutcome1 n ≤ 1 := by
    rw [weakIVWitnessOutcome1_def, Real.sqrt_le_one, div_le_one (by linarith)]
    linarith
  rw [ae_iff, weakIVWitnessMeasure_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply, Set.indicator_apply, Set.mem_ofPred_eq,
    psiB_witness_eval, Bool.false_eq_true, ↓reduceIte, mul_one, Pi.one_apply, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hb_nonneg]
  norm_num
  intro h
  linarith

/-- **Non-vacuity witness for Condition 1** (lines 243–250):
on the nontrivial space `Obs Bool`, for every `n ≥ 4`, `weakIVWitnessMeasure n` is a probability
measure with `E[ψ_a] = 1 / √n`, `E[ψ_b] = 1 / √n`, exact score covariance matrix
`weakIVWitnessSigma` (`PosDef`), `|ψ_a| ≤ 4` everywhere, and `|ψ_b| ≤ 4` almost surely. -/
theorem weakIVWitnessMeasure_properties :
    Nontrivial (Obs Bool) ∧
      weakIVWitnessSigma.PosDef ∧
      ∀ n : ℕ, 4 ≤ n →
        IsProbabilityMeasure (weakIVWitnessMeasure n) ∧
        (∫ o, psiA weakIVWitnessPropensity weakIVWitnessTreatmentMean o
          ∂weakIVWitnessMeasure n = 1 / Real.sqrt n) ∧
        (∫ o, psiB weakIVWitnessPropensity weakIVWitnessOutcomeMean o
          ∂weakIVWitnessMeasure n = 1 / Real.sqrt n) ∧
        (TauCeti.covMatrix ((weakIVWitnessMeasure n).map weakIVWitnessScoreVec) =
          weakIVWitnessSigma) ∧
        (∀ o : Obs Bool, |psiA weakIVWitnessPropensity weakIVWitnessTreatmentMean o| ≤ 4) ∧
        (∀ᵐ o ∂weakIVWitnessMeasure n,
          |psiB weakIVWitnessPropensity weakIVWitnessOutcomeMean o| ≤ 4) := by
  refine ⟨⟨⟨(0, false, false, false), (1, false, false, false), by simp⟩⟩,
    weakIVWitnessSigma_posDef, fun n hn ↦ ?_⟩
  exact ⟨isProbabilityMeasure_weakIVWitnessMeasure hn,
    integral_psiA_weakIVWitnessMeasure hn,
    integral_psiB_weakIVWitnessMeasure hn,
    covMatrix_weakIVWitnessMeasure hn,
    abs_psiA_weakIVWitnessMeasure_le,
    ae_abs_psiB_weakIVWitnessMeasure_le hn⟩

end WeakIVWitnessModel

/-! ### 2. Distributional Counterexample for the Sign Error in Lemma 2 and Theorem 2 -/

section WeakIVSignErratumCounterexample

/-- Repaired Theorem 2 weak-IV limiting functional $(c_a N_b - c_b N_a)/(c_a^2 + c_a N_a)$
evaluated at `c_a = c_b = 1` on `v = (N_a, N_b)`. -/
noncomputable def weakIVRepairedLimit (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (v 1 - v 0) / (1 + v 0)

/-- Definitional equality for `weakIVRepairedLimit`. -/
theorem weakIVRepairedLimit_def (v : EuclideanSpace ℝ (Fin 2)) :
    weakIVRepairedLimit v = (v 1 - v 0) / (1 + v 0) := by rfl

/-- Unamended Theorem 2 weak-IV limiting functional $(c_a N_b + c_b N_a)/(c_a^2 - c_a N_a)$
(Equation (7), line 282) evaluated at `c_a = c_b = 1` on `v = (N_a, N_b)`. -/
noncomputable def weakIVUnamendedLimit (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (v 1 + v 0) / (1 - v 0)

/-- Definitional equality for `weakIVUnamendedLimit`. -/
theorem weakIVUnamendedLimit_def (v : EuclideanSpace ℝ (Fin 2)) :
    weakIVUnamendedLimit v = (v 1 + v 0) / (1 - v 0) := by rfl

/-- Repaired Lemma 2 weak-IV limiting functional $(N_b + c_b)/(c_a + N_a) - c_b/c_a$
evaluated at `c_a = c_b = 1` on `v = (N_a, N_b)`. -/
noncomputable def weakIVLemma2RepairedLimit (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (v 1 + 1) / (1 + v 0) - 1

/-- Definitional equality for `weakIVLemma2RepairedLimit`. -/
theorem weakIVLemma2RepairedLimit_def (v : EuclideanSpace ℝ (Fin 2)) :
    weakIVLemma2RepairedLimit v = (v 1 + 1) / (1 + v 0) - 1 := by rfl

/-- Unamended Lemma 2 weak-IV limiting functional $(N_b + c_b)/(c_a - N_a) - c_b/c_a$
(**Lemma 2**, line 539) evaluated at `c_a = c_b = 1` on `v = (N_a, N_b)`. -/
noncomputable def weakIVLemma2UnamendedLimit (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (v 1 + 1) / (1 - v 0) - 1

/-- Definitional equality for `weakIVLemma2UnamendedLimit`. -/
theorem weakIVLemma2UnamendedLimit_def (v : EuclideanSpace ℝ (Fin 2)) :
    weakIVLemma2UnamendedLimit v = (v 1 + 1) / (1 - v 0) - 1 := by rfl

private lemma gaussianReal_zero_one_Ioi_neg (a : ℝ) :
    gaussianReal 0 1 (Ioi (-a)) = gaussianReal 0 1 (Iio a) := by
  have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  conv_rhs => rw [← hneg]
  rw [Measure.map_apply measurable_neg measurableSet_Iio,
    show (fun x : ℝ ↦ -x) ⁻¹' Iio a = Ioi (-a) by ext x; simp]

private lemma gaussianReal_zero_one_Ioi_add_Iio (a : ℝ) :
    gaussianReal 0 1 (Ioi a) + gaussianReal 0 1 (Iio a) = 1 := by
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hdisj : Disjoint (Ioi a) (Iio a) := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1 h2
  have hunion : Ioi a ∪ Iio a = ({a} : Set ℝ)ᶜ := by
    ext x; simp only [mem_union, mem_Ioi, mem_Iio, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ lt_or_gt_of_ne h |>.symm⟩
  rw [← measure_union hdisj measurableSet_Iio, hunion,
    measure_compl (measurableSet_singleton a) (measure_ne_top _ _),
    measure_singleton, tsub_zero, measure_univ]

private lemma gaussianReal_zero_one_Ioi_zero : gaussianReal 0 1 (Ioi 0) = 2⁻¹ := by
  have hsum := gaussianReal_zero_one_Ioi_add_Iio 0
  have hsymm : gaussianReal 0 1 (Ioi 0) = gaussianReal 0 1 (Iio 0) := by
    simpa using gaussianReal_zero_one_Ioi_neg 0
  rw [← hsymm, ← two_mul] at hsum
  rw [← one_mul (gaussianReal 0 1 (Ioi 0)),
    ← ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_assoc, hsum, mul_one]

private lemma gaussianReal_zero_one_Iio_zero : gaussianReal 0 1 (Iio 0) = 2⁻¹ := by
  simpa [gaussianReal_zero_one_Ioi_zero] using (gaussianReal_zero_one_Ioi_neg 0).symm

private lemma gaussianReal_zero_one_Ioc_pos {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 1 (Ioc a b) := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero (Ioc a b), ENNReal.ofReal_pos,
    setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg 0 1 _)
      (integrable_gaussianPDFReal 0 1).integrableOn,
    show Function.support (gaussianPDFReal 0 1) = Set.univ from by
      ext x; simp [(gaussianPDFReal_pos 0 1 x one_ne_zero).ne'],
    Set.univ_inter, Real.volume_Ioc, ENNReal.ofReal_pos]
  exact sub_pos.mpr hab

private lemma gaussianReal_zero_one_Ioi_lt_half {a : ℝ} (ha : 0 < a) :
    gaussianReal 0 1 (Ioi a) < 2⁻¹ := by
  have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hsum : gaussianReal 0 1 (Ioi a) + gaussianReal 0 1 (Ioc 0 a) = 2⁻¹ := by
    rw [add_comm, ← measure_union hdisj measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi ha.le,
      gaussianReal_zero_one_Ioi_zero]
  rw [← hsum]
  exact ENNReal.lt_add_right (measure_ne_top _ _) (gaussianReal_zero_one_Ioc_pos ha).ne'

private lemma map_toLp_proj_pi_gaussianReal :
    ((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map (WithLp.toLp 2)).map
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let proj : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun z ↦ (z 0, z 1)
  have hproj_meas : Measurable proj := by fun_prop
  rw [Measure.map_map hproj_meas (by fun_prop)]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have hpre : (proj ∘ WithLp.toLp 2) ⁻¹' (s ×ˢ t) =
      Set.pi Set.univ (Fin.cases s (fun _ ↦ t)) := by
    ext x; simp only [Function.comp_apply, proj, mem_preimage, mem_prod, mem_univ_pi]
    refine ⟨fun ⟨hx0, hx1⟩ i ↦ ?_, fun h ↦ ⟨h 0, h 1⟩⟩
    fin_cases i
    · exact hx0
    · exact hx1
  rw [Measure.map_apply (hproj_meas.comp (by fun_prop)) (hs.prod ht), hpre, Measure.pi_pi,
    Fin.prod_univ_two]
  rfl

private lemma map_rot_multivariateGaussian_weakIVWitnessSigma :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVWitnessSigma).map
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1 - v 0)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let rotMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -1, 1]
  have hcov : rotMat * weakIVWitnessSigma * rotMat.transpose = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [rotMat, weakIVWitnessSigma_def, Matrix.mul_apply, Fin.sum_univ_two]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) weakIVWitnessSigma_posDef.posSemidef rotMat 0
  rw [map_zero, add_zero, hcov, TauCeti.Probability.multivariateGaussian_one_eq_map_pi] at haff
  simp only [PiLp.zero_apply] at haff
  let proj : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun z ↦ (z 0, z 1)
  have hproj_meas : Measurable proj := by fun_prop
  have hlhs : proj ∘ (fun v : EuclideanSpace ℝ (Fin 2) ↦ rotMat.toEuclideanLin v + 0) =
      fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1 - v 0) := by
    ext v <;> simp [proj, rotMat, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg, add_comm]
  calc
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVWitnessSigma).map
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1 - v 0))
        = ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVWitnessSigma).map
            (fun v ↦ rotMat.toEuclideanLin v + 0)).map proj := by
          rw [Measure.map_map hproj_meas (by fun_prop), hlhs]
    _ = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      rw [haff]; exact map_toLp_proj_pi_gaussianReal

private lemma map_prod_gaussianReal_repaired_Ioi_zero (c : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ p.2 / (c + p.1)) (Ioi 0) = 2⁻¹ := by
  let g : ℝ × ℝ → ℝ := fun p ↦ p.2 / (c + p.1)
  have hg_meas : Measurable g := measurable_snd.div (measurable_const.add measurable_fst)
  rw [Measure.map_apply hg_meas measurableSet_Ioi]
  have hset : g ⁻¹' Ioi 0 = (Ioi (-c) ×ˢ Ioi 0) ∪ (Iio (-c) ×ˢ Iio 0) := by
    ext ⟨x, y⟩; simp only [g, mem_preimage, mem_Ioi, mem_union, mem_prod, mem_Iio, div_pos_iff]
    exact ⟨by rintro (⟨hy, hx⟩ | ⟨hy, hx⟩) <;> [exact Or.inl ⟨by linarith, hy⟩;
      exact Or.inr ⟨by linarith, hy⟩],
      by rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> [exact Or.inl ⟨hy, by linarith⟩;
      exact Or.inr ⟨hy, by linarith⟩]⟩
  have hdisj : Disjoint (Ioi (-c) ×ˢ Ioi (0 : ℝ)) (Iio (-c) ×ˢ Iio (0 : ℝ)) :=
    Set.disjoint_left.mpr fun ⟨x, y⟩ hx1 hx2 ↦ not_lt_of_gt hx1.1 hx2.1
  rw [hset, measure_union hdisj (measurableSet_Iio.prod measurableSet_Iio),
    Measure.prod_prod, Measure.prod_prod, gaussianReal_zero_one_Ioi_zero,
    gaussianReal_zero_one_Iio_zero, ← add_mul, gaussianReal_zero_one_Ioi_add_Iio (-c), one_mul]

private lemma map_prod_gaussianReal_unamended_Ioi_lt {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ (p.2 + k * p.1) / (c - p.1)) (Ioi 0) < 2⁻¹ := by
  let μ₀ : Measure ℝ := gaussianReal 0 1
  let g : ℝ × ℝ → ℝ := fun p ↦ (p.2 + k * p.1) / (c - p.1)
  have hg_meas : Measurable g :=
    (measurable_snd.add (measurable_const.mul measurable_fst)).div
      (measurable_const.sub measurable_fst)
  rw [Measure.map_apply hg_meas measurableSet_Ioi, Measure.prod_apply (hg_meas measurableSet_Ioi)]
  let f : ℝ → ℝ := fun x ↦ (μ₀ {y : ℝ | (x, y) ∈ g ⁻¹' Ioi 0}).toReal
  have hf_eq (x : ℝ) : μ₀ {y : ℝ | (x, y) ∈ g ⁻¹' Ioi 0} =
      if x < c then μ₀ (Ioi (-(k * x))) else if c < x then μ₀ (Iio (-(k * x))) else 0 := by
    by_cases hx1 : x < c
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]; congr 1; ext y
      simp only [g, mem_ofPred_eq, mem_preimage, mem_Ioi, div_pos_iff]
      exact ⟨by rintro (⟨hy, _⟩ | ⟨_, _⟩) <;> linarith, fun hy ↦ Or.inl ⟨by linarith, by linarith⟩⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1]
      by_cases hx2 : c < x
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx2 h]; congr 1; ext y
        simp only [g, mem_ofPred_eq, mem_preimage, mem_Ioi, mem_Iio, div_pos_iff]
        exact ⟨by rintro (⟨_, _⟩ | ⟨hy, _⟩) <;> linarith,
          fun hy ↦ Or.inr ⟨by linarith, by linarith⟩⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx2]
        have hx_eq : x = c := le_antisymm (not_lt.mp hx2) (not_lt.mp hx1)
        have hemp : {y : ℝ | (x, y) ∈ g ⁻¹' Ioi 0} = ∅ := by ext y; simp [g, hx_eq]
        rw [hemp, measure_empty]
  have hf_meas : Measurable f := by
    refine ENNReal.measurable_toReal.comp ?_
    rw [show (fun x : ℝ ↦ μ₀ {y : ℝ | (x, y) ∈ g ⁻¹' Ioi 0}) =
        fun x : ℝ ↦ if x < c then μ₀ (Ioi (-(k * x)))
          else if c < x then μ₀ (Iio (-(k * x))) else 0 from funext hf_eq]
    exact Measurable.ite measurableSet_Iio
      (Monotone.measurable fun a b hab ↦
        measure_mono (Ioi_subset_Ioi (neg_le_neg (mul_le_mul_of_nonneg_left hab hk.le))))
      (Measurable.ite measurableSet_Ioi
        (Antitone.measurable fun a b hab ↦
          measure_mono (Iio_subset_Iio (neg_le_neg (mul_le_mul_of_nonneg_left hab hk.le))))
        measurable_const)
  have hf_bound (x : ℝ) : 0 ≤ f x ∧ f x ≤ 1 :=
    ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)⟩
  have hf_int : Integrable f μ₀ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hf_bound x).1]; exact (hf_bound x).2)
  have hneg_mp : MeasurePreserving (MeasurableEquiv.neg ℝ) μ₀ μ₀ :=
    ⟨measurable_neg, by simpa [μ₀] using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have hf_neg_int : Integrable (fun x ↦ f (-x)) μ₀ :=
    hneg_mp.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr hf_int
  have hsymm_int : ∫ x, f (-x) ∂μ₀ = ∫ x, f x ∂μ₀ := hneg_mp.integral_comp' f
  have hlt_one_of_pos {a : ℝ} (ha : 0 < a) :
      (gaussianReal 0 1 (Iio (-a))).toReal + (gaussianReal 0 1 (Ioi a)).toReal < 1 := by
    have hsum : gaussianReal 0 1 (Iio (-a)) + gaussianReal 0 1 (Ioi a) < 1 := by
      have h1 : gaussianReal 0 1 (Iio (-a)) < 2⁻¹ := by
        rw [← gaussianReal_zero_one_Ioi_neg (-a), neg_neg]
        exact gaussianReal_zero_one_Ioi_lt_half ha
      exact (ENNReal.add_lt_add h1 (gaussianReal_zero_one_Ioi_lt_half ha)).trans_eq
        ENNReal.inv_two_add_inv_two
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have hle := (ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top _ _, measure_ne_top _ _⟩) ENNReal.one_ne_top).mpr hsum
    rwa [ENNReal.toReal_one] at hle
  have hpair_le : ∀ᵐ x ∂μ₀, f x + f (-x) ≤ 1 := by
    have _ : NullSingletonClass μ₀ := nullSingletonClass_gaussianReal one_ne_zero
    have hne : ∀ᵐ x ∂μ₀, x ≠ c ∧ x ≠ -c := ae_iff.mpr <| measure_mono_null
      (fun x hx ↦ by
        simpa only [mem_ofPred_eq, not_and_or, ne_eq, not_not, mem_union, mem_singleton_iff]
          using hx) (measure_union_null (measure_singleton _) (measure_singleton _))
    filter_upwards [hne] with x ⟨hx1, hxm1⟩
    dsimp [f]; rw [hf_eq x, hf_eq (-x)]
    by_cases hlt : x < c
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      by_cases hgt : -c < x
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : -x < c) h, mul_neg, neg_neg]
        change (gaussianReal 0 1 (Ioi (-(k * x)))).toReal +
          (gaussianReal 0 1 (Ioi (k * x))).toReal ≤ 1
        rw [gaussianReal_zero_one_Ioi_neg (k * x), ← ENNReal.toReal_add
          (measure_ne_top _ _) (measure_ne_top _ _), add_comm,
          gaussianReal_zero_one_Ioi_add_Iio (k * x), ENNReal.toReal_one]
      · have hlt_m : x < -c := lt_of_le_of_ne (not_lt.mp hgt) hxm1
        have hneg_gt : c < -x := by linarith
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg_gt.le),
          ite_eq_left_iff.mpr fun h ↦ absurd hneg_gt h, mul_neg, neg_neg]
        have h := hlt_one_of_pos (a := -(k * x)) (by nlinarith)
        rw [neg_neg, add_comm] at h
        exact h.le
    · have hgt : c < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx1)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
        ite_eq_left_iff.mpr fun h ↦ absurd hgt h,
        ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : -x < c) h, mul_neg, neg_neg]
      exact (hlt_one_of_pos (a := k * x) (by nlinarith)).le
  have hpair_lt_on_Ioi : ∀ x ∈ Ioi c, f x + f (-x) < 1 := fun x hx ↦ by
    have hgt : c < x := hx
    dsimp [f]
    rw [hf_eq x, hf_eq (-x),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
      ite_eq_left_iff.mpr fun h ↦ absurd hgt h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : -x < c) h, mul_neg, neg_neg]
    exact hlt_one_of_pos (a := k * x) (by nlinarith)
  have hdiff_pos : 0 < ∫ x : ℝ, ((1 : ℝ) - (f x + f (-x))) ∂μ₀ := by
    rw [integral_pos_iff_support_of_nonneg_ae (hpair_le.mono fun _ hx ↦ sub_nonneg.mpr hx)
      ((integrable_const 1).sub (hf_int.add hf_neg_int))]
    have hsub : Ioi c ⊆ Function.support (fun x : ℝ ↦ (1 : ℝ) - (f x + f (-x))) := fun x hx ↦ by
      simp only [Function.mem_support, ne_eq, sub_eq_zero]; exact (hpair_lt_on_Ioi x hx).ne'
    exact ((gaussianReal_zero_one_Ioc_pos (by linarith : c < c + 1)).trans_le
      (measure_mono Ioc_subset_Ioi_self)).trans_le (measure_mono hsub)
  have h2int_lt : 2 * ∫ x, f x ∂μ₀ < 1 := by
    rw [integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ f x + f (-x))
        (integrable_const 1) (hf_int.add hf_neg_int),
      integral_add hf_int hf_neg_int, hsymm_int, ← two_mul, integral_const,
      probReal_univ, one_smul] at hdiff_pos
    linarith
  have hint_eq_lint :
      ∫⁻ x, μ₀ {y : ℝ | (x, y) ∈ g ⁻¹' Ioi 0} ∂μ₀ = ENNReal.ofReal (∫ x, f x ∂μ₀) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun x ↦ (hf_bound x).1)]
    exact lintegral_congr fun x ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  change ∫⁻ x, μ₀ {y : ℝ | (x, y) ∈ g ⁻¹' Ioi 0} ∂μ₀ < 2⁻¹
  rw [hint_eq_lint, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)

private lemma map_weakIVRepairedLimit_Ioi_zero :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVWitnessSigma).map
      weakIVRepairedLimit) (Ioi 0) = 2⁻¹ := by
  let g : ℝ × ℝ → ℝ := fun p ↦ p.2 / (1 + p.1)
  have hg_meas : Measurable g := measurable_snd.div (measurable_const.add measurable_fst)
  have hcomp : g ∘ (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1 - v 0)) = weakIVRepairedLimit := by
    ext v; rfl
  rw [← hcomp, ← Measure.map_map hg_meas (by fun_prop),
    map_rot_multivariateGaussian_weakIVWitnessSigma]
  exact map_prod_gaussianReal_repaired_Ioi_zero 1

private lemma map_weakIVUnamendedLimit_Ioi_zero_lt :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVWitnessSigma).map
      weakIVUnamendedLimit) (Ioi 0) < 2⁻¹ := by
  let g : ℝ × ℝ → ℝ := fun p ↦ (p.2 + 2 * p.1) / (1 - p.1)
  have hg_meas : Measurable g :=
    (measurable_snd.add (measurable_const.mul measurable_fst)).div
      (measurable_const.sub measurable_fst)
  have hcomp : g ∘ (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1 - v 0)) =
      weakIVUnamendedLimit := by
    ext v; simp only [Function.comp_apply, g, weakIVUnamendedLimit_def]; ring_nf
  rw [← hcomp, ← Measure.map_map hg_meas (by fun_prop),
    map_rot_multivariateGaussian_weakIVWitnessSigma]
  exact map_prod_gaussianReal_unamended_Ioi_lt one_pos zero_lt_two

/-- **Counterexample to unamended Theorem 2** (Equation (7),
line 282): for $\gamma = \mathcal{N}(0, \Sigma_{ab})$ with
$\Sigma_{ab} = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$ and $c_a = c_b = 1$, the pushforward
law of the repaired limit $(c_a N_b - c_b N_a)/(c_a^2 + c_a N_a)$ differs from the pushforward
law of the unamended formula $(c_a N_b + c_b N_a)/(c_a^2 - c_a N_a)$ (they assign `1 / 2` and a
value strictly less than `1 / 2`, respectively, to `(0, ∞)`). -/
theorem unamended_vs_repaired_weakIV_law_ne :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVWitnessSigma).map
        weakIVRepairedLimit ≠
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVWitnessSigma).map
        weakIVUnamendedLimit := by
  intro h
  have h1 := congrArg (fun ν : Measure ℝ ↦ ν (Ioi 0)) h
  rw [map_weakIVRepairedLimit_Ioi_zero] at h1
  exact map_weakIVUnamendedLimit_Ioi_zero_lt.ne h1.symm

/-- **Counterexample to unamended Lemma 2** (line 539): for
$\gamma = \mathcal{N}(0, \Sigma_{ab})$ with
$\Sigma_{ab} = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$ and $c_a = c_b = 1$, the pushforward
law of the repaired limit $(N_b + c_b)/(c_a + N_a) - c_b/c_a$ differs from the pushforward
law of the unamended formula $(N_b + c_b)/(c_a - N_a) - c_b/c_a$. -/
theorem unamended_vs_repaired_lemma2_law_ne :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVWitnessSigma).map
        weakIVLemma2RepairedLimit ≠
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVWitnessSigma).map
        weakIVLemma2UnamendedLimit := by
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVWitnessSigma
  have hrep_meas : Measurable weakIVLemma2RepairedLimit :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.add_const (1 : ℝ)).div
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.const_add (1 : ℝ))).sub_const 1
  have hunam_meas : Measurable weakIVLemma2UnamendedLimit :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.add_const (1 : ℝ)).div
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.const_sub (1 : ℝ))).sub_const 1
  have hrep0_meas : Measurable weakIVRepairedLimit :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.sub
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable).div
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.const_add 1)
  have hunam0_meas : Measurable weakIVUnamendedLimit :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.add
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable).div
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.const_sub 1)
  have hrep_set : weakIVLemma2RepairedLimit ⁻¹' Ioi 0 = weakIVRepairedLimit ⁻¹' Ioi 0 := by
    ext v; simp only [mem_preimage, mem_Ioi, weakIVLemma2RepairedLimit_def, weakIVRepairedLimit_def]
    by_cases hv0 : 1 + v 0 = 0
    · simp [hv0]
    · rw [div_sub_one hv0, show v 1 + 1 - (1 + v 0) = v 1 - v 0 by ring]
  have hunam_set : weakIVLemma2UnamendedLimit ⁻¹' Ioi 0 = weakIVUnamendedLimit ⁻¹' Ioi 0 := by
    ext v
    simp only [mem_preimage, mem_Ioi, weakIVLemma2UnamendedLimit_def, weakIVUnamendedLimit_def]
    by_cases hv0 : 1 - v 0 = 0
    · simp [hv0]
    · rw [div_sub_one hv0, show v 1 + 1 - (1 - v 0) = v 1 + v 0 by ring]
  intro h
  have h1 := congrArg (fun ν : Measure ℝ ↦ ν (Ioi 0)) h
  change (γ.map weakIVLemma2RepairedLimit) (Ioi 0) =
    (γ.map weakIVLemma2UnamendedLimit) (Ioi 0) at h1
  rw [Measure.map_apply hrep_meas measurableSet_Ioi,
    Measure.map_apply hunam_meas measurableSet_Ioi, hrep_set, hunam_set,
    ← Measure.map_apply hrep0_meas measurableSet_Ioi,
    ← Measure.map_apply hunam0_meas measurableSet_Ioi,
    map_weakIVRepairedLimit_Ioi_zero] at h1
  exact map_weakIVUnamendedLimit_Ioi_zero_lt.ne h1.symm

end WeakIVSignErratumCounterexample

/-! ### 3. Full Disproofs under All Standing Hypotheses (`n ≥ 1`, `IsTrueNuisance`) -/

section WeakIVTrueModel

/-- Asymptotic covariance matrix $\Sigma_{ab} = \begin{pmatrix} 1 & 1 \\ 1 & 5 \end{pmatrix}$
for the `n ≥ 1` `IsTrueNuisance` weak-IV model. -/
def weakIVTrueSigma : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 5]

/-- Definitional equality for `weakIVTrueSigma`. -/
@[grind =]
theorem weakIVTrueSigma_def : weakIVTrueSigma = !![1, 1; 1, 5] := by rfl

/-- `weakIVTrueSigma` is symmetric positive definite (`det = 4 > 0`, `tr = 6 > 0`). -/
theorem weakIVTrueSigma_posDef : weakIVTrueSigma.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have hquad : star x ⬝ᵥ weakIVTrueSigma.mulVec x = (x 0 + x 1) ^ 2 + 4 * x 1 ^ 2 := by
      simp [weakIVTrueSigma_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (by ext i; fin_cases i <;> simp [hx0, hx1])
      nlinarith [sq_pos_of_ne_zero hx0]
    · nlinarith [sq_pos_of_ne_zero hx1, sq_nonneg (x 0 + x 1)]

/-- Treated-arm treatment probability $p_1(n) = \frac{1}{2} + \frac{1}{4\sqrt{n}}$. -/
noncomputable def weakIVTrueProb1 (n : ℕ) : ℝ := 1 / 2 + (4 * Real.sqrt n)⁻¹

/-- Definitional equality for `weakIVTrueProb1`. -/
theorem weakIVTrueProb1_def (n : ℕ) :
    weakIVTrueProb1 n = 1 / 2 + (4 * Real.sqrt n)⁻¹ := by rfl

/-- Untreated-arm treatment probability $p_0(n) = \frac{1}{2} - \frac{1}{4\sqrt{n}}$. -/
noncomputable def weakIVTrueProb0 (n : ℕ) : ℝ := 1 / 2 - (4 * Real.sqrt n)⁻¹

/-- Definitional equality for `weakIVTrueProb0`. -/
theorem weakIVTrueProb0_def (n : ℕ) :
    weakIVTrueProb0 n = 1 / 2 - (4 * Real.sqrt n)⁻¹ := by rfl

/-- Constant propensity score $m_n(z, x) = 1 / 2$ for the 8-point `IsTrueNuisance` model. -/
noncomputable def weakIVTruePropensity : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2

/-- Definitional equality for `weakIVTruePropensity`. -/
theorem weakIVTruePropensity_def :
    weakIVTruePropensity = fun (_ : Bool) (_ : Bool) ↦ (1 / 2 : ℝ) := by rfl

/-- Pointwise evaluation of `weakIVTruePropensity`. -/
@[simp, grind =]
theorem weakIVTruePropensity_apply (z x : Bool) :
    weakIVTruePropensity z x = 1 / 2 := by rfl

/-- True treatment regression $r_n(z, x) = E_{P_n}[A \mid Z = z]$ for the 8-point model. -/
noncomputable def weakIVTrueTreatmentMean (n : ℕ) : Bool → Bool → ℝ :=
  fun z _ ↦ if z then weakIVTrueProb1 n else weakIVTrueProb0 n

/-- Definitional equality for `weakIVTrueTreatmentMean`. -/
theorem weakIVTrueTreatmentMean_def (n : ℕ) :
    weakIVTrueTreatmentMean n =
      fun z _ ↦ if z then weakIVTrueProb1 n else weakIVTrueProb0 n := by rfl

/-- Pointwise evaluation of `weakIVTrueTreatmentMean`. -/
@[simp, grind =]
theorem weakIVTrueTreatmentMean_apply (n : ℕ) (z x : Bool) :
    weakIVTrueTreatmentMean n z x = if z then weakIVTrueProb1 n else weakIVTrueProb0 n := by rfl

/-- True outcome regression $g_n(z, x) = E_{P_n}[Y \mid Z = z] = r_n(z, x)$ for the 8-point
model. -/
noncomputable def weakIVTrueOutcomeMean (n : ℕ) : Bool → Bool → ℝ :=
  fun z _ ↦ if z then weakIVTrueProb1 n else weakIVTrueProb0 n

/-- Definitional equality for `weakIVTrueOutcomeMean`. -/
theorem weakIVTrueOutcomeMean_def (n : ℕ) :
    weakIVTrueOutcomeMean n =
      fun z _ ↦ if z then weakIVTrueProb1 n else weakIVTrueProb0 n := by rfl

/-- Pointwise evaluation of `weakIVTrueOutcomeMean`. -/
@[simp, grind =]
theorem weakIVTrueOutcomeMean_apply (n : ℕ) (z x : Bool) :
    weakIVTrueOutcomeMean n z x = if z then weakIVTrueProb1 n else weakIVTrueProb0 n := by rfl

/-- Eight-point discrete probability law $P_n$ on `Obs Bool` with `Z ~ Ber(1/2)`,
`A | Z = z ~ Ber(p_z(n))`, and `Y = (if A then 1 else 0) + W` with independent `W ∈ {-1, 1}`
(`1/2` each). Satisfies both `IsTrueNuisance` and `WeakIVCondition` for all `n ≥ 1`. -/
noncomputable def weakIVTrueMeasure (n : ℕ) : Measure (Obs Bool) :=
  ((ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb1 n) • Measure.dirac (2, true, true, false) +
    ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb1 n) • Measure.dirac (0, true, true, false)) +
   (ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb0 n) • Measure.dirac (1, false, true, false) +
    ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb0 n) • Measure.dirac (-1, false, true, false))) +
  ((ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb0 n) • Measure.dirac (2, true, false, false) +
    ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb0 n) • Measure.dirac (0, true, false, false)) +
   (ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb1 n) • Measure.dirac (1, false, false, false) +
    ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb1 n) • Measure.dirac (-1, false, false, false)))

/-- Definitional equality for `weakIVTrueMeasure`. -/
theorem weakIVTrueMeasure_def (n : ℕ) :
    weakIVTrueMeasure n =
      ((ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb1 n) • Measure.dirac (2, true, true, false) +
        ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb1 n) • Measure.dirac (0, true, true, false)) +
       (ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb0 n) • Measure.dirac (1, false, true, false) +
        ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb0 n) •
          Measure.dirac (-1, false, true, false))) +
      ((ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb0 n) • Measure.dirac (2, true, false, false) +
        ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb0 n) • Measure.dirac (0, true, false, false)) +
       (ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb1 n) • Measure.dirac (1, false, false, false) +
        ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb1 n) •
          Measure.dirac (-1, false, false, false))) := by rfl

private lemma weakIVTrueProb_inv_le (n : ℕ) : (4 * Real.sqrt n)⁻¹ ≤ (1 / 4 : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
    have hsq : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn1
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    linarith

private lemma weakIVTrueProb0_pos (n : ℕ) : 0 < weakIVTrueProb0 n := by
  dsimp [weakIVTrueProb0]; linarith [weakIVTrueProb_inv_le n]

private lemma weakIVTrueProb1_pos (n : ℕ) : 0 < weakIVTrueProb1 n := by
  have hnn : 0 ≤ (4 * Real.sqrt n)⁻¹ := by positivity
  dsimp [weakIVTrueProb1]; linarith

private lemma weakIVTrueProb_add (n : ℕ) : weakIVTrueProb1 n + weakIVTrueProb0 n = 1 := by
  dsimp [weakIVTrueProb1, weakIVTrueProb0]; ring

private lemma weakIVTrueProb_sub (n : ℕ) :
    weakIVTrueProb1 n - weakIVTrueProb0 n = (1 / 2 : ℝ) / Real.sqrt n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [weakIVTrueProb1, weakIVTrueProb0]
  · have hsqrt : Real.sqrt n ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    dsimp [weakIVTrueProb1, weakIVTrueProb0]
    field_simp [hsqrt]; ring

/-- For every `n : ℕ`, `weakIVTrueMeasure n` is a probability measure on `Obs Bool`. -/
theorem weakIVTrueMeasure_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (weakIVTrueMeasure n) where
  measure_univ := by
    have hw1 : 0 ≤ (1 / 4 : ℝ) * weakIVTrueProb1 n := by linarith [weakIVTrueProb1_pos n]
    have hw0 : 0 ≤ (1 / 4 : ℝ) * weakIVTrueProb0 n := by linarith [weakIVTrueProb0_pos n]
    have h2w1 : ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb1 n) +
        ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb1 n) =
        ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb1 n + (1 / 4 : ℝ) * weakIVTrueProb1 n) :=
      (ENNReal.ofReal_add hw1 hw1).symm
    have h2w0 : ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb0 n) +
        ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb0 n) =
        ENNReal.ofReal ((1 / 4 : ℝ) * weakIVTrueProb0 n + (1 / 4 : ℝ) * weakIVTrueProb0 n) :=
      (ENNReal.ofReal_add hw0 hw0).symm
    simp only [weakIVTrueMeasure_def, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [h2w1, h2w0, ← ENNReal.ofReal_add (add_nonneg hw1 hw1) (add_nonneg hw0 hw0),
      ← ENNReal.ofReal_add (add_nonneg hw0 hw0) (add_nonneg hw1 hw1),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hw1 hw1) (add_nonneg hw0 hw0))
        (add_nonneg (add_nonneg hw0 hw0) (add_nonneg hw1 hw1)),
      show ((1 / 4 : ℝ) * weakIVTrueProb1 n + (1 / 4 : ℝ) * weakIVTrueProb1 n +
          ((1 / 4 : ℝ) * weakIVTrueProb0 n + (1 / 4 : ℝ) * weakIVTrueProb0 n)) +
        ((1 / 4 : ℝ) * weakIVTrueProb0 n + (1 / 4 : ℝ) * weakIVTrueProb0 n +
          ((1 / 4 : ℝ) * weakIVTrueProb1 n + (1 / 4 : ℝ) * weakIVTrueProb1 n)) = 1 by
        linarith [weakIVTrueProb_add n], ENNReal.ofReal_one]

private lemma integrable_weakIVTrueMeasure (n : ℕ) (f : Obs Bool → ℝ) :
    Integrable f (weakIVTrueMeasure n) := by
  have hd (p : Obs Bool) (w : ℝ) : Integrable f (ENNReal.ofReal w • Measure.dirac p) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [weakIVTrueMeasure_def]
  exact (((hd _ _).add_measure (hd _ _)).add_measure ((hd _ _).add_measure (hd _ _))).add_measure
    (((hd _ _).add_measure (hd _ _)).add_measure ((hd _ _).add_measure (hd _ _)))

private lemma integral_weakIVTrueMeasure (n : ℕ) (f : Obs Bool → ℝ) :
    ∫ o, f o ∂weakIVTrueMeasure n =
      (1 / 4 : ℝ) * weakIVTrueProb1 n * (f (2, true, true, false) + f (0, true, true, false) +
        f (1, false, false, false) + f (-1, false, false, false)) +
      (1 / 4 : ℝ) * weakIVTrueProb0 n * (f (1, false, true, false) + f (-1, false, true, false) +
        f (2, true, false, false) + f (0, true, false, false)) := by
  have hw1 : 0 ≤ (1 / 4 : ℝ) * weakIVTrueProb1 n := by linarith [weakIVTrueProb1_pos n]
  have hw0 : 0 ≤ (1 / 4 : ℝ) * weakIVTrueProb0 n := by linarith [weakIVTrueProb0_pos n]
  have hd (p : Obs Bool) (w : ℝ) : Integrable f (ENNReal.ofReal w • Measure.dirac p) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [weakIVTrueMeasure_def,
    integral_add_measure
      (((hd _ _).add_measure (hd _ _)).add_measure ((hd _ _).add_measure (hd _ _)))
      (((hd _ _).add_measure (hd _ _)).add_measure ((hd _ _).add_measure (hd _ _))),
    integral_add_measure ((hd _ _).add_measure (hd _ _)) ((hd _ _).add_measure (hd _ _)),
    integral_add_measure ((hd _ _).add_measure (hd _ _)) ((hd _ _).add_measure (hd _ _)),
    integral_add_measure (hd _ _) (hd _ _), integral_add_measure (hd _ _) (hd _ _),
    integral_add_measure (hd _ _) (hd _ _), integral_add_measure (hd _ _) (hd _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal hw1, ENNReal.toReal_ofReal hw0]; ring

private lemma stronglyMeasurable_covarInstSigma_bool (f : Bool → Bool → ℝ) :
    StronglyMeasurable[covarInstSigma Bool] (fun o : Obs Bool ↦ f o.2.2.1 (covariate o)) := by
  let h : Bool × Bool → ℝ := fun p ↦ f p.1 p.2
  have hh : Measurable h := measurable_of_finite h
  rw [show (fun o : Obs Bool ↦ f o.2.2.1 (covariate o)) =
    h ∘ (fun o : Obs Bool ↦ (o.2.2.1, o.2.2.2))
    by ext ⟨y, a, z, x⟩; simp [covariate_mk, h]]
  exact (hh.comp (comap_measurable _)).stronglyMeasurable

/-- Exact `IsTrueNuisance` verification for the 8-point weak-IV measure `weakIVTrueMeasure n`
for every `n : ℕ`. -/
theorem weakIVTrueMeasure_isTrueNuisance (n : ℕ) :
    IsTrueNuisance (weakIVTrueMeasure n) weakIVTruePropensity
      (weakIVTrueTreatmentMean n) (weakIVTrueOutcomeMean n) := by
  classical
  let _ := weakIVTrueMeasure_isProbabilityMeasure n
  have hint (f : Obs Bool → ℝ) : Integrable f (weakIVTrueMeasure n) :=
    integrable_weakIVTrueMeasure n f
  have hp0 : weakIVTrueProb0 n = 1 - weakIVTrueProb1 n := by linarith [weakIVTrueProb_add n]
  rw [isTrueNuisance_iff]
  refine ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const, fun _ ↦ measurable_const,
    fun _ ↦ by norm_num [weakIVTruePropensity_apply], ?_, ?_, ?_⟩
  · refine (ae_eq_condExp_of_forall_setIntegral_eq covarSigma_le (hint _)
      (fun _ _ _ ↦ (hint _).integrableOn) ?_
      measurable_const.stronglyMeasurable.aestronglyMeasurable).symm
    rintro s ⟨t, ht_meas, rfl⟩ _
    rw [← integral_indicator (covarSigma_le _ ⟨t, ht_meas, rfl⟩),
      ← integral_indicator (covarSigma_le _ ⟨t, ht_meas, rfl⟩),
      integral_weakIVTrueMeasure, integral_weakIVTrueMeasure]
    simp only [Set.indicator_apply, Set.mem_preimage, covariate_mk, instrument_true,
      instrument_false]
    by_cases hu : false ∈ t
    · simp only [hu, ↓reduceIte]
      change 1 / 4 * weakIVTrueProb1 n * (1 * 2⁻¹ + 1 * 2⁻¹ + 1 * 2⁻¹ + 1 * 2⁻¹) +
          1 / 4 * weakIVTrueProb0 n * (1 * 2⁻¹ + 1 * 2⁻¹ + 1 * 2⁻¹ + 1 * 2⁻¹) = _
      ring
    · simp [hu]
  · refine (ae_eq_condExp_of_forall_setIntegral_eq covarInstSigma_le (hint _)
      (fun _ _ _ ↦ (hint _).integrableOn) ?_
      (stronglyMeasurable_covarInstSigma_bool
        (weakIVTrueTreatmentMean n)).aestronglyMeasurable).symm
    rintro s ⟨t, ht_meas, rfl⟩ _
    rw [← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      ← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      integral_weakIVTrueMeasure, integral_weakIVTrueMeasure]
    simp only [Set.indicator_apply, Set.mem_preimage, treatment_true, treatment_false,
      weakIVTrueTreatmentMean_apply, ↓reduceIte, Bool.false_eq_true]
    by_cases ht : (true, false) ∈ t <;> by_cases hf : (false, false) ∈ t <;>
      simp [ht, hf, hp0] <;> ring
  · refine (ae_eq_condExp_of_forall_setIntegral_eq covarInstSigma_le (hint _)
      (fun _ _ _ ↦ (hint _).integrableOn) ?_
      (stronglyMeasurable_covarInstSigma_bool
        (weakIVTrueOutcomeMean n)).aestronglyMeasurable).symm
    rintro s ⟨t, ht_meas, rfl⟩ _
    rw [← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      ← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      integral_weakIVTrueMeasure, integral_weakIVTrueMeasure]
    simp only [Set.indicator_apply, Set.mem_preimage, outcome_mk,
      weakIVTrueOutcomeMean_apply, ↓reduceIte, Bool.false_eq_true]
    by_cases ht : (true, false) ∈ t <;> by_cases hf : (false, false) ∈ t <;>
      simp [ht, hf, hp0] <;> ring

private lemma psiA_weakIVTrue_eval (n : ℕ) (y : ℝ) (a z x : Bool) :
    psiA weakIVTruePropensity (weakIVTrueTreatmentMean n) (y, a, z, x) =
      if a = z then (1 : ℝ) else -1 := by
  cases a <;> cases z <;>
    simp [psiA_apply, weakIVTruePropensity_apply, weakIVTrueTreatmentMean_apply,
      weakIVTrueProb1, weakIVTrueProb0] <;> ring

private lemma psiB_weakIVTrue_eval (n : ℕ) (y : ℝ) (a z x : Bool) :
    psiB weakIVTruePropensity (weakIVTrueOutcomeMean n) (y, a, z, x) =
      (if z then (2 : ℝ) else -2) * y - (if z then (1 : ℝ) else -1) := by
  cases z <;> simp [psiB_apply, weakIVTruePropensity_apply, weakIVTrueOutcomeMean_apply] <;>
    linarith [weakIVTrueProb_add n]

private lemma integral_psiA_weakIVTrueMeasure (n : ℕ) :
    ∫ o, psiA weakIVTruePropensity (weakIVTrueTreatmentMean n) o ∂weakIVTrueMeasure n =
      (1 / 2 : ℝ) / Real.sqrt n := by
  rw [integral_weakIVTrueMeasure]; simp only [psiA_weakIVTrue_eval]; norm_num
  linarith [weakIVTrueProb_sub n]

private lemma integral_psiB_weakIVTrueMeasure (n : ℕ) :
    ∫ o, psiB weakIVTruePropensity (weakIVTrueOutcomeMean n) o ∂weakIVTrueMeasure n =
      (1 / 2 : ℝ) / Real.sqrt n := by
  rw [integral_weakIVTrueMeasure]; simp only [psiB_weakIVTrue_eval]; norm_num
  linarith [weakIVTrueProb_sub n]

private lemma measurable_weakIVTrue_psiA (n : ℕ) :
    Measurable (psiA weakIVTruePropensity (weakIVTrueTreatmentMean n)) := by
  have hZ : MeasurableSet {o : Obs Bool | o.2.2.1 = true} :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) (MeasurableSet.singleton true)
  have hT : MeasurableSet {o : Obs Bool | o.2.1 = true} :=
    (measurable_fst.comp measurable_snd) (MeasurableSet.singleton true)
  rw [show psiA weakIVTruePropensity (weakIVTrueTreatmentMean n) =
      fun o : Obs Bool ↦ (if o.2.1 = true then (1 : ℝ) else -1) *
        (if o.2.2.1 = true then (1 : ℝ) else -1) by
    ext ⟨y, a, z, x⟩; rw [psiA_weakIVTrue_eval]; cases a <;> cases z <;> norm_num]
  exact (Measurable.ite hT measurable_const measurable_const).mul
    (Measurable.ite hZ measurable_const measurable_const)

private lemma measurable_weakIVTrue_psiB (n : ℕ) :
    Measurable (psiB weakIVTruePropensity (weakIVTrueOutcomeMean n)) := by
  have hZ : MeasurableSet {o : Obs Bool | o.2.2.1 = true} :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) (MeasurableSet.singleton true)
  rw [show psiB weakIVTruePropensity (weakIVTrueOutcomeMean n) =
      fun o : Obs Bool ↦ (if o.2.2.1 = true then (2 : ℝ) else -2) * o.1 -
        (if o.2.2.1 = true then (1 : ℝ) else -1) by
    ext ⟨y, a, z, x⟩; exact psiB_weakIVTrue_eval n y a z x]
  exact ((Measurable.ite hZ measurable_const measurable_const).mul measurable_fst).sub
    (Measurable.ite hZ measurable_const measurable_const)

private lemma measurable_weakIVTrue_influenceVec (n : ℕ) :
    Measurable (influenceVec weakIVTruePropensity
      (weakIVTrueTreatmentMean n) (weakIVTrueOutcomeMean n)) := by
  rw [funext (influenceVec_def weakIVTruePropensity
    (weakIVTrueTreatmentMean n) (weakIVTrueOutcomeMean n))]
  refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact measurable_weakIVTrue_psiA n
  · exact measurable_weakIVTrue_psiB n

private lemma influenceCovMatrix_weakIVTrueMeasure (n : ℕ) (i j : Fin 2) :
    influenceCovMatrix (weakIVTrueMeasure n) weakIVTruePropensity
      (weakIVTrueTreatmentMean n) (weakIVTrueOutcomeMean n) i j =
      weakIVTrueSigma i j - ((1 / 2 : ℝ) / Real.sqrt n) ^ 2 := by
  let _ := weakIVTrueMeasure_isProbabilityMeasure n
  let V : Obs Bool → EuclideanSpace ℝ (Fin 2) :=
    influenceVec weakIVTruePropensity (weakIVTrueTreatmentMean n) (weakIVTrueOutcomeMean n)
  have hLp : MemLp V 2 (weakIVTrueMeasure n) :=
    (memLp_two_iff_integrable_sq_norm
      (measurable_weakIVTrue_influenceVec n).aestronglyMeasurable).mpr
      (integrable_weakIVTrueMeasure n _)
  have hcoord (k : Fin 2) : MemLp (fun o : Obs Bool ↦ V o k) 2 (weakIVTrueMeasure n) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hLp
  have hV0 : (fun o : Obs Bool ↦ V o 0) = psiA weakIVTruePropensity (weakIVTrueTreatmentMean n) :=
    funext fun o ↦ influenceVec_apply_zero _ _ _ o
  have hV1 : (fun o : Obs Bool ↦ V o 1) = psiB weakIVTruePropensity (weakIVTrueOutcomeMean n) :=
    funext fun o ↦ influenceVec_apply_one _ _ _ o
  have hA_Lp : MemLp (psiA weakIVTruePropensity (weakIVTrueTreatmentMean n)) 2
      (weakIVTrueMeasure n) := hV0 ▸ hcoord 0
  have hB_Lp : MemLp (psiB weakIVTruePropensity (weakIVTrueOutcomeMean n)) 2
      (weakIVTrueMeasure n) := hV1 ▸ hcoord 1
  rw [influenceCovMatrix_def, ProbabilityTheory.covMatrix_map_apply hLp i j]
  fin_cases i <;> fin_cases j
  · change cov[fun ω ↦ V ω 0, fun ω ↦ V ω 0; weakIVTrueMeasure n] = _
    rw [hV0, covariance_eq_sub hA_Lp hA_Lp, integral_psiA_weakIVTrueMeasure,
      integral_weakIVTrueMeasure]
    simp only [Pi.mul_apply, psiA_weakIVTrue_eval]
    norm_num [weakIVTrueSigma_def]; linarith [weakIVTrueProb_add n]
  · change cov[fun ω ↦ V ω 0, fun ω ↦ V ω 1; weakIVTrueMeasure n] = _
    rw [hV0, hV1, covariance_eq_sub hA_Lp hB_Lp, integral_psiA_weakIVTrueMeasure,
      integral_psiB_weakIVTrueMeasure, integral_weakIVTrueMeasure]
    simp only [Pi.mul_apply, psiA_weakIVTrue_eval, psiB_weakIVTrue_eval]
    norm_num [weakIVTrueSigma_def]; linarith [weakIVTrueProb_add n]
  · change cov[fun ω ↦ V ω 1, fun ω ↦ V ω 0; weakIVTrueMeasure n] = _
    rw [hV0, hV1, covariance_eq_sub hB_Lp hA_Lp, integral_psiA_weakIVTrueMeasure,
      integral_psiB_weakIVTrueMeasure, integral_weakIVTrueMeasure]
    simp only [Pi.mul_apply, psiA_weakIVTrue_eval, psiB_weakIVTrue_eval]
    norm_num [weakIVTrueSigma_def]; linarith [weakIVTrueProb_add n]
  · change cov[fun ω ↦ V ω 1, fun ω ↦ V ω 1; weakIVTrueMeasure n] = _
    rw [hV1, covariance_eq_sub hB_Lp hB_Lp, integral_psiB_weakIVTrueMeasure,
      integral_weakIVTrueMeasure]
    simp only [Pi.mul_apply, psiB_weakIVTrue_eval]
    norm_num [weakIVTrueSigma_def]; linarith [weakIVTrueProb_add n]

private lemma ae_bound_weakIVTrueMeasure (n : ℕ) :
    ∀ᵐ o ∂weakIVTrueMeasure n,
      |psiA weakIVTruePropensity (weakIVTrueTreatmentMean n) o| ≤ 7 ∧
      |psiB weakIVTruePropensity (weakIVTrueOutcomeMean n) o| ≤ 7 := by
  rw [ae_iff, weakIVTrueMeasure_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply, Set.indicator_apply, Set.mem_ofPred_eq,
    psiA_weakIVTrue_eval, psiB_weakIVTrue_eval, Pi.one_apply]
  norm_num

/-- **Condition 1 for all `n ≥ 1`**: the 8-point sequence
`weakIVTrueMeasure` with true conditional-expectation nuisances satisfies `WeakIVCondition` with
`c_a = 1 / 2`, `c_b = 1 / 2`, `c = 7`, and `SigmaAb = weakIVTrueSigma = !![1, 1; 1, 5]`. -/
theorem weakIVTrueMeasure_weakIVCondition :
    WeakIVCondition weakIVTrueMeasure (fun _ ↦ weakIVTruePropensity)
      weakIVTrueTreatmentMean weakIVTrueOutcomeMean (1 / 2) (1 / 2) 7 weakIVTrueSigma := by
  rw [weakIVCondition_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, weakIVTrueSigma_posDef,
    fun _ _ _ ↦ ⟨measurable_const, measurable_const, measurable_const⟩,
    fun n _ ↦ integral_psiA_weakIVTrueMeasure n,
    fun n _ ↦ integral_psiB_weakIVTrueMeasure n, fun i j ↦ ?_,
    fun n _ ↦ ae_bound_weakIVTrueMeasure n⟩
  have hsqrt : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hsq : Tendsto (fun n : ℕ ↦ weakIVTrueSigma i j - ((1 / 2 : ℝ) / Real.sqrt n) ^ 2)
      atTop (𝓝 (weakIVTrueSigma i j)) := by simpa using tendsto_const_nhds.sub (hsqrt.pow 2)
  exact hsq.congr fun n ↦ (influenceCovMatrix_weakIVTrueMeasure n i j).symm

/-- Repaired Theorem 2 limiting functional $(c_a N_b - c_b N_a)/(c_a^2 + c_a N_a)$ at
`c_a = c_b = 1 / 2`. -/
private noncomputable def weakIVTrueRepairedLimit (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((1 / 2 : ℝ) * v 1 - (1 / 2 : ℝ) * v 0) / ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) * v 0)

/-- Unamended Theorem 2 limiting functional $(c_a N_b + c_b N_a)/(c_a^2 - c_a N_a)$ at
`c_a = c_b = 1 / 2`. -/
private noncomputable def weakIVTrueUnamendedLimit (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((1 / 2 : ℝ) * v 1 + (1 / 2 : ℝ) * v 0) / ((1 / 2 : ℝ) ^ 2 - (1 / 2 : ℝ) * v 0)

/-- Repaired Lemma 2 limiting functional $(N_b + c_b)/(c_a + N_a) - c_b/c_a$ at
`c_a = c_b = 1 / 2`. -/
private noncomputable def weakIVTrueLemma2RepairedLimit (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (v 1 + 1 / 2) / (1 / 2 + v 0) - (1 / 2) / (1 / 2)

/-- Unamended Lemma 2 limiting functional $(N_b + c_b)/(c_a - N_a) - c_b/c_a$ at
`c_a = c_b = 1 / 2`. -/
private noncomputable def weakIVTrueLemma2UnamendedLimit (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (v 1 + 1 / 2) / (1 / 2 - v 0) - (1 / 2) / (1 / 2)

private lemma map_rot_multivariateGaussian_weakIVTrueSigma :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVTrueSigma).map
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, (v 1 - v 0) / 2)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let rotMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -1 / 2, 1 / 2]
  have hcov : rotMat * weakIVTrueSigma * rotMat.transpose = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [rotMat, weakIVTrueSigma_def, Matrix.mul_apply, Fin.sum_univ_two]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) weakIVTrueSigma_posDef.posSemidef rotMat 0
  rw [map_zero, add_zero, hcov, TauCeti.Probability.multivariateGaussian_one_eq_map_pi] at haff
  simp only [PiLp.zero_apply] at haff
  let proj : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun z ↦ (z 0, z 1)
  have hlhs : proj ∘ (fun v : EuclideanSpace ℝ (Fin 2) ↦ rotMat.toEuclideanLin v + 0) =
      fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, (v 1 - v 0) / 2) := by
    ext v
    · simp [proj, rotMat, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    · simp only [Function.comp_apply, proj, add_zero, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, rotMat, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  calc
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVTrueSigma).map
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, (v 1 - v 0) / 2))
        = ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVTrueSigma).map
            (fun v ↦ rotMat.toEuclideanLin v + 0)).map proj := by
          rw [Measure.map_map (by fun_prop) (by fun_prop), hlhs]
    _ = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      rw [haff]; exact map_toLp_proj_pi_gaussianReal

private lemma measurable_weakIVTrueRepairedLimit : Measurable weakIVTrueRepairedLimit :=
  (((measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable).sub
    (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable))).div
    (measurable_const.add
      (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable))

private lemma measurable_weakIVTrueUnamendedLimit : Measurable weakIVTrueUnamendedLimit :=
  (((measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable).add
    (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable))).div
    (measurable_const.sub
      (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable))

private lemma map_weakIVTrueRepairedLimit_Ioi_zero :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVTrueSigma).map
      weakIVTrueRepairedLimit) (Ioi 0) = 2⁻¹ := by
  let g : ℝ × ℝ → ℝ := fun p ↦ p.2 / (1 / 2 + p.1)
  have hg_meas : Measurable g := measurable_snd.div (measurable_const.add measurable_fst)
  have hcomp : g ∘ (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, (v 1 - v 0) / 2)) =
      fun v ↦ weakIVTrueRepairedLimit v / 2 := by
    ext v; simp only [Function.comp_apply, g, weakIVTrueRepairedLimit]
    rw [show (1 / 2 : ℝ) * v 1 - 1 / 2 * v 0 = (1 / 2) * (v 1 - v 0) by ring,
      show (1 / 2 : ℝ) ^ 2 + 1 / 2 * v 0 = (1 / 2) * (1 / 2 + v 0) by ring,
      mul_div_mul_left _ _ (by norm_num)]; ring
  rw [Measure.map_apply measurable_weakIVTrueRepairedLimit measurableSet_Ioi,
    show weakIVTrueRepairedLimit ⁻¹' Ioi 0 =
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ weakIVTrueRepairedLimit v / 2) ⁻¹' Ioi 0 by
      ext v; simp [mem_preimage, mem_Ioi], ← hcomp,
    ← Measure.map_apply (hg_meas.comp (by fun_prop)) measurableSet_Ioi,
    ← Measure.map_map hg_meas (by fun_prop), map_rot_multivariateGaussian_weakIVTrueSigma]
  exact map_prod_gaussianReal_repaired_Ioi_zero (1 / 2)

private lemma map_weakIVTrueUnamendedLimit_Ioi_zero_lt :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVTrueSigma).map
      weakIVTrueUnamendedLimit) (Ioi 0) < 2⁻¹ := by
  let g : ℝ × ℝ → ℝ := fun p ↦ (p.2 + 1 * p.1) / (1 / 2 - p.1)
  have hg_meas : Measurable g :=
    (measurable_snd.add (measurable_const.mul measurable_fst)).div
      (measurable_const.sub measurable_fst)
  have hcomp : g ∘ (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, (v 1 - v 0) / 2)) =
      fun v ↦ weakIVTrueUnamendedLimit v / 2 := by
    ext v; simp only [Function.comp_apply, g, weakIVTrueUnamendedLimit]
    rw [show (1 / 2 : ℝ) * v 1 + 1 / 2 * v 0 = (1 / 2) * (v 1 + v 0) by ring,
      show (1 / 2 : ℝ) ^ 2 - 1 / 2 * v 0 = (1 / 2) * (1 / 2 - v 0) by ring,
      mul_div_mul_left _ _ (by norm_num)]; ring
  rw [Measure.map_apply measurable_weakIVTrueUnamendedLimit measurableSet_Ioi,
    show weakIVTrueUnamendedLimit ⁻¹' Ioi 0 =
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ weakIVTrueUnamendedLimit v / 2) ⁻¹' Ioi 0 by
      ext v; simp [mem_preimage, mem_Ioi], ← hcomp,
    ← Measure.map_apply (hg_meas.comp (by fun_prop)) measurableSet_Ioi,
    ← Measure.map_map hg_meas (by fun_prop), map_rot_multivariateGaussian_weakIVTrueSigma]
  exact map_prod_gaussianReal_unamended_Ioi_lt (by norm_num) one_pos

private lemma map_weakIVTrueLemma2RepairedLimit_Ioi_zero :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVTrueSigma).map
      weakIVTrueLemma2RepairedLimit) (Ioi 0) = 2⁻¹ := by
  have hl2_meas : Measurable weakIVTrueLemma2RepairedLimit :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.add_const (1 / 2 : ℝ)).div
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.const_add (1 / 2 : ℝ))).sub_const _
  have hpre : weakIVTrueLemma2RepairedLimit ⁻¹' Ioi 0 = weakIVTrueRepairedLimit ⁻¹' Ioi 0 := by
    ext v; simp only [mem_preimage, mem_Ioi, weakIVTrueLemma2RepairedLimit, weakIVTrueRepairedLimit]
    by_cases hv0 : 1 / 2 + v 0 = 0
    · rw [hv0, show (1 / 2 : ℝ) ^ 2 + 1 / 2 * v 0 = 0 by linarith, div_zero, div_zero,
        div_self (by norm_num)]; norm_num
    · rw [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), div_sub_one hv0,
        show v 1 + 1 / 2 - (1 / 2 + v 0) = v 1 - v 0 by ring,
        show (1 / 2 : ℝ) * v 1 - 1 / 2 * v 0 = (1 / 2) * (v 1 - v 0) by ring,
        show (1 / 2 : ℝ) ^ 2 + 1 / 2 * v 0 = (1 / 2) * (1 / 2 + v 0) by ring,
        mul_div_mul_left _ _ (by norm_num)]
  rw [Measure.map_apply hl2_meas measurableSet_Ioi, hpre,
    ← Measure.map_apply measurable_weakIVTrueRepairedLimit measurableSet_Ioi,
    map_weakIVTrueRepairedLimit_Ioi_zero]

private lemma map_weakIVTrueLemma2UnamendedLimit_Ioi_zero_lt :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) weakIVTrueSigma).map
      weakIVTrueLemma2UnamendedLimit) (Ioi 0) < 2⁻¹ := by
  have hl2_meas : Measurable weakIVTrueLemma2UnamendedLimit :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.add_const (1 / 2 : ℝ)).div
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.const_sub (1 / 2 : ℝ))).sub_const _
  have hpre : weakIVTrueLemma2UnamendedLimit ⁻¹' Ioi 0 = weakIVTrueUnamendedLimit ⁻¹' Ioi 0 := by
    ext v; simp only [mem_preimage, mem_Ioi, weakIVTrueLemma2UnamendedLimit,
      weakIVTrueUnamendedLimit]
    by_cases hv0 : 1 / 2 - v 0 = 0
    · rw [hv0, show (1 / 2 : ℝ) ^ 2 - 1 / 2 * v 0 = 0 by linarith, div_zero, div_zero,
        div_self (by norm_num)]; norm_num
    · rw [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), div_sub_one hv0,
        show v 1 + 1 / 2 - (1 / 2 - v 0) = v 1 + v 0 by ring,
        show (1 / 2 : ℝ) * v 1 + 1 / 2 * v 0 = (1 / 2) * (v 1 + v 0) by ring,
        show (1 / 2 : ℝ) ^ 2 - 1 / 2 * v 0 = (1 / 2) * (1 / 2 - v 0) by ring,
        mul_div_mul_left _ _ (by norm_num)]
  rw [Measure.map_apply hl2_meas measurableSet_Ioi, hpre,
    ← Measure.map_apply measurable_weakIVTrueUnamendedLimit measurableSet_Ioi]
  exact map_weakIVTrueUnamendedLimit_Ioi_zero_lt

private lemma weakIVTrue_iIndepFun (n : ℕ) :
    iIndepFun (fun (k : Fin n) (ω : Fin n → Obs Bool) ↦ ω k)
      (Measure.pi fun _ : Fin n ↦ weakIVTrueMeasure n) := by
  let _ := weakIVTrueMeasure_isProbabilityMeasure n
  exact iIndepFun_pi (X := fun _ (o : Obs Bool) ↦ o) fun _ ↦ aemeasurable_id

private lemma weakIVTrue_identDistrib (n : ℕ) (k : Fin n) :
    IdentDistrib (fun ω : Fin n → Obs Bool ↦ ω k) id
      (Measure.pi fun _ : Fin n ↦ weakIVTrueMeasure n) (weakIVTrueMeasure n) := by
  let _ := weakIVTrueMeasure_isProbabilityMeasure n
  exact ⟨(measurable_pi_apply k).aemeasurable, aemeasurable_id, by
    rw [(measurePreserving_eval (fun _ : Fin n ↦ weakIVTrueMeasure n) k).map_eq, Measure.map_id]⟩

/-- **Full disproof of unamended Lemma 2** (line 539):
under all standing hypotheses (`IsTrueNuisance` for all `n ≥ 1`, `WeakIVCondition`, row-wise
i.i.d. `iIndepFun` and `IdentDistrib`, and `HasLaw Z (multivariateGaussian 0 SigmaAb) P'`), the
oracle ratio difference fails to converge in distribution to the unamended formula
$(N_b + c_b)/(c_a - N_a) - c_b/c_a$. -/
theorem not_unamended_lemma2_weakIV :
    ∃ (P : ℕ → Measure (Obs Bool)) (hP : ∀ n, IsProbabilityMeasure (P n))
      (m r g : ℕ → Bool → Bool → ℝ) (c_a c_b c : ℝ) (SigmaAb : Matrix (Fin 2) (Fin 2) ℝ)
      (Ω : ℕ → Type) (hΩ : ∀ n, MeasurableSpace (Ω n))
      (μ : (n : ℕ) → @Measure (Ω n) (hΩ n))
      (hμ : ∀ n, @IsProbabilityMeasure (Ω n) (hΩ n) (μ n))
      (O : (n : ℕ) → Ω n → Fin n → Obs Bool)
      (Ω' : Type) (hΩ' : MeasurableSpace Ω')
      (P' : @Measure Ω' hΩ') (hP' : @IsProbabilityMeasure Ω' hΩ' P')
      (Z : Ω' → EuclideanSpace ℝ (Fin 2)),
      let _ : ∀ n, IsProbabilityMeasure (P n) := hP
      let _ : ∀ n, MeasurableSpace (Ω n) := hΩ
      let _ : ∀ n, IsProbabilityMeasure (μ n) := hμ
      let _ : MeasurableSpace Ω' := hΩ'
      let _ : IsProbabilityMeasure P' := hP'
      (∀ n : ℕ, 1 ≤ n → IsTrueNuisance (P n) (m n) (r n) (g n)) ∧
      WeakIVCondition P m r g c_a c_b c SigmaAb ∧
      (∀ n : ℕ, 1 ≤ n → iIndepFun (fun k : Fin n ↦ fun ω ↦ O n ω k) (μ n)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ k : Fin n, IdentDistrib (fun ω ↦ O n ω k) id (μ n) (P n)) ∧
      HasLaw Z (multivariateGaussian 0 SigmaAb) P' ∧
      ¬ TendstoInDistribution
          (fun (n : ℕ) (ω : Ω n) ↦
            empiricalMean n (O n ω) (psiB (m n) (g n)) /
              empiricalMean n (O n ω) (psiA (m n) (r n)) -
            (∫ o, psiB (m n) (g n) o ∂P n) / (∫ o, psiA (m n) (r n) o ∂P n))
          atTop
          (fun ω' : Ω' ↦ (Z ω' 1 + c_b) / (c_a - Z ω' 0) - c_b / c_a)
          μ P' := by
  let hP := weakIVTrueMeasure_isProbabilityMeasure
  let μ : (n : ℕ) → Measure (Fin n → Obs Bool) :=
    fun n ↦ Measure.pi fun _ : Fin n ↦ weakIVTrueMeasure n
  let hμ : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ let _ := hP n; inferInstance
  let P' : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 weakIVTrueSigma
  refine ⟨weakIVTrueMeasure, hP, (fun _ ↦ weakIVTruePropensity), weakIVTrueTreatmentMean,
    weakIVTrueOutcomeMean, 1 / 2, 1 / 2, 7, weakIVTrueSigma, _, (fun _ ↦ inferInstance), μ, hμ,
    (fun _ ω ↦ ω), _, inferInstance, P', inferInstance, id, ?_⟩
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 weakIVTrueSigma) P' := ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨fun n _ ↦ weakIVTrueMeasure_isTrueNuisance n, weakIVTrueMeasure_weakIVCondition,
    fun n _ ↦ weakIVTrue_iIndepFun n, fun n _ k ↦ weakIVTrue_identDistrib n k, hZ, fun hcontra ↦ ?_⟩
  have hrep := tendstoInDistribution_oracle_ratio_sub_weakIV
    weakIVTrueMeasure_weakIVCondition (fun n _ ↦ weakIVTrue_iIndepFun n)
    (fun n _ k ↦ weakIVTrue_identDistrib n k) hZ
  have hval := congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) (Ioi 0))
    (tendsto_nhds_unique (X := ProbabilityMeasure ℝ) hrep.tendsto hcontra.tendsto)
  simp only [id_eq] at hval
  change (P'.map weakIVTrueLemma2RepairedLimit) (Ioi 0) =
    (P'.map weakIVTrueLemma2UnamendedLimit) (Ioi 0) at hval
  rw [map_weakIVTrueLemma2RepairedLimit_Ioi_zero] at hval
  exact map_weakIVTrueLemma2UnamendedLimit_Ioi_zero_lt.ne hval.symm

/-- **Full disproof of unamended Theorem 2** (Equation (7),
line 282): under all standing hypotheses (`IsTrueNuisance` for all
`n ≥ 1`, `WeakIVCondition`, `WeakIVNuisanceCondition`, row-wise i.i.d. `iIndepFun` and
`IdentDistrib`, and `HasLaw Z (multivariateGaussian 0 SigmaAb) P'`), the DRML estimator difference
fails to converge in distribution to the unamended formula
$(c_a N_b + c_b N_a)/(c_a^2 - c_a N_a)$. -/
theorem not_unamended_theorem2_weakIV :
    ∃ (P : ℕ → Measure (Obs Bool)) (hP : ∀ n, IsProbabilityMeasure (P n))
      (m r g : ℕ → Bool → Bool → ℝ) (c_a c_b c : ℝ) (SigmaAb : Matrix (Fin 2) (Fin 2) ℝ)
      (Ω : ℕ → Type) (hΩ : ∀ n, MeasurableSpace (Ω n))
      (μ : (n : ℕ) → @Measure (Ω n) (hΩ n))
      (hμ : ∀ n, @IsProbabilityMeasure (Ω n) (hΩ n) (μ n))
      (O : (n : ℕ) → Ω n → Fin n → Obs Bool)
      (m_hat r_hat g_hat : (n : ℕ) → Ω n → Bool → Bool → ℝ)
      (Ω' : Type) (hΩ' : MeasurableSpace Ω')
      (P' : @Measure Ω' hΩ') (hP' : @IsProbabilityMeasure Ω' hΩ' P')
      (Z : Ω' → EuclideanSpace ℝ (Fin 2)),
      let _ : ∀ n, IsProbabilityMeasure (P n) := hP
      let _ : ∀ n, MeasurableSpace (Ω n) := hΩ
      let _ : ∀ n, IsProbabilityMeasure (μ n) := hμ
      let _ : MeasurableSpace Ω' := hΩ'
      let _ : IsProbabilityMeasure P' := hP'
      (∀ n : ℕ, 1 ≤ n → IsTrueNuisance (P n) (m n) (r n) (g n)) ∧
      WeakIVCondition P m r g c_a c_b c SigmaAb ∧
      WeakIVNuisanceCondition μ O m r g m_hat r_hat g_hat ∧
      (∀ n : ℕ, 1 ≤ n → iIndepFun (fun k : Fin n ↦ fun ω ↦ O n ω k) (μ n)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ k : Fin n, IdentDistrib (fun ω ↦ O n ω k) id (μ n) (P n)) ∧
      HasLaw Z (multivariateGaussian 0 SigmaAb) P' ∧
      ¬ TendstoInDistribution
          (fun (n : ℕ) (ω : Ω n) ↦
            empiricalMean n (O n ω) (psiB (m_hat n ω) (g_hat n ω)) /
              empiricalMean n (O n ω) (psiA (m_hat n ω) (r_hat n ω)) -
            (∫ o, psiB (m n) (g n) o ∂P n) / (∫ o, psiA (m n) (r n) o ∂P n))
          atTop
          (fun ω' : Ω' ↦ (c_a * Z ω' 1 + c_b * Z ω' 0) / (c_a ^ 2 - c_a * Z ω' 0))
          μ P' := by
  let hP := weakIVTrueMeasure_isProbabilityMeasure
  let μ : (n : ℕ) → Measure (Fin n → Obs Bool) :=
    fun n ↦ Measure.pi fun _ : Fin n ↦ weakIVTrueMeasure n
  let hμ : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ let _ := hP n; inferInstance
  let m_hat : (n : ℕ) → (Fin n → Obs Bool) → Bool → Bool → ℝ := fun _ _ ↦ weakIVTruePropensity
  let r_hat : (n : ℕ) → (Fin n → Obs Bool) → Bool → Bool → ℝ :=
    fun n _ ↦ weakIVTrueTreatmentMean n
  let g_hat : (n : ℕ) → (Fin n → Obs Bool) → Bool → Bool → ℝ :=
    fun n _ ↦ weakIVTrueOutcomeMean n
  let P' : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 weakIVTrueSigma
  refine ⟨weakIVTrueMeasure, hP, (fun _ ↦ weakIVTruePropensity), weakIVTrueTreatmentMean,
    weakIVTrueOutcomeMean, 1 / 2, 1 / 2, 7, weakIVTrueSigma, _, (fun _ ↦ inferInstance), μ, hμ,
    (fun _ ω ↦ ω), m_hat, r_hat, g_hat, _, inferInstance, P', inferInstance, id, ?_⟩
  have hnuis : WeakIVNuisanceCondition μ (fun _ ω ↦ ω) (fun _ ↦ weakIVTruePropensity)
      weakIVTrueTreatmentMean weakIVTrueOutcomeMean m_hat r_hat g_hat := by
    rw [weakIVNuisanceCondition_iff]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · simp_rw [empiricalMean_def]
      exact AEMeasurable.const_mul (Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_weakIVTrue_psiA n).comp (measurable_pi_apply k)).aemeasurable _
    · simp_rw [empiricalMean_def]
      exact AEMeasurable.const_mul (Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_weakIVTrue_psiB n).comp (measurable_pi_apply k)).aemeasurable _
    · simp only [m_hat, r_hat, sub_self, mul_zero, abs_zero, not_le.mpr hε, Set.ofPred_false,
        measureReal_empty, tendsto_const_nhds]
    · simp only [m_hat, g_hat, sub_self, mul_zero, abs_zero, not_le.mpr hε, Set.ofPred_false,
        measureReal_empty, tendsto_const_nhds]
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 weakIVTrueSigma) P' := ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨fun n _ ↦ weakIVTrueMeasure_isTrueNuisance n, weakIVTrueMeasure_weakIVCondition,
    hnuis, fun n _ ↦ weakIVTrue_iIndepFun n, fun n _ k ↦ weakIVTrue_identDistrib n k, hZ,
    fun hcontra ↦ ?_⟩
  have hrep := tendstoInDistribution_drmlEst_sub_weakIV
    weakIVTrueMeasure_weakIVCondition hnuis (fun n _ ↦ weakIVTrue_iIndepFun n)
    (fun n _ k ↦ weakIVTrue_identDistrib n k) hZ
  have hval := congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) (Ioi 0))
    (tendsto_nhds_unique (X := ProbabilityMeasure ℝ) hrep.tendsto hcontra.tendsto)
  simp only [id_eq] at hval
  change (P'.map weakIVTrueRepairedLimit) (Ioi 0) =
    (P'.map weakIVTrueUnamendedLimit) (Ioi 0) at hval
  rw [map_weakIVTrueRepairedLimit_Ioi_zero] at hval
  exact map_weakIVTrueUnamendedLimit_Ioi_zero_lt.ne hval.symm

end WeakIVTrueModel

end Papers.arxiv_2506_10449

end
