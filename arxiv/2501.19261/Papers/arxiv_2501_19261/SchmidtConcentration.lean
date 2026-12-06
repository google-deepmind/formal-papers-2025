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

public import PaperLib.MeasureTheory.OptimalTransport.Concentration.Basic
public import Papers.arxiv_2501_19261.SphereConcentration
public import Papers.arxiv_2501_19261.SchmidtOrbitAverages

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2501_19261.UnitaryProdConcentration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Instances.Matrix

/-!
# Schmidt-Orbit Typicality, Normal Lévy Families, Milman Product Theorem, and Exponential Bounds

This module formalizes Section 4.1 (lines 629–679) of
Iannotti–Esposito–Campos Venuti–Hamma (`arXiv:2501.19261v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Bhatia–Davis variance and Chebyshev typicality** (Eqs. 35–38): `bhatiaDavis_variance_le`,
   repaired Eq. (36) `variance_bipartiteStabilizerEntropy_le_Mbar_mul_one_sub`, Eq. (37)
   `variance_bipartiteStabilizerEntropy_schmidtRef_le`, $O(1/d)$ bound
   `variance_bipartiteStabilizerEntropy_schmidtRef_le_inv_dim`, and Chebyshev bounds
   `haarProd_abs_bipartiteStabilizerEntropy_sub_avgM_ge_le` and
   `haarProd_abs_bipartiteStabilizerEntropy_sub_avgM_ge_le_inv_dim`.
2. **Lévy families, median-to-mean, and Milman product**: `levyConcentrationFunc`,
   `IsNormalLevyFamilyWith`, `IsNormalLevyFamily`, `isLevyFamily_of_isNormalLevyFamilyWith`,
   `isNormalLevyFamilyWith_uniformSphereMeasure`, `lipschitz_mean_concentration_of_levyThickening`,
   `SumMetricProd`, `prodMeasure_sumMetricProd_thickening_compl_le`, and
   `isNormalLevyFamilyWith_prod_min`.
3. **Schmidt-orbit Lipschitz bounds and exponential typicality**:
   `abs_two_pow_mul_trace_pauliQ_schmidtOrbit_sub_le`, `abs_linearSE_schmidtOrbit_sub_le`,
   `abs_linearSE_bipartiteTensor_pureStateDensity_sub_le`,
   `haarProd_abs_linearSE_separable_sub_avgM_ge_le_exp`,
   `haarProd_abs_bipartiteStabilizerEntropy_sub_avgM_ge_le_exp`, and
   `haarProd_abs_linearSE_schmidtRef_sub_avgM_ge_le_exp`.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v1`):
  - Section 4.1 (lines 629–679, Eqs. 35–38 and lines 658–677).

## Formalization Notes

- Section 4.1, Eq. (36) (line 640): prints $\bar{M}(\boldsymbol{\lambda})^2 -
  \bar{M}(\boldsymbol{\lambda})$ instead of $\bar{M}(\boldsymbol{\lambda})(1 -
  \bar{M}(\boldsymbol{\lambda}))$; repaired in
  `variance_bipartiteStabilizerEntropy_le_Mbar_mul_one_sub` (see `ErrataCounterexamples.lean`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Matrix Kronecker InnerProductSpace NNReal ENNReal BigOperators Topology

namespace Papers.arxiv_2501_19261

/-! ### Part 1: Bhatia–Davis Variance Bound and Chebyshev Typicality (Eqs. 35–38) -/

private lemma scUnitary (m : Type*) [Fintype m] [DecidableEq m] :
    SecondCountableTopology (Matrix.unitaryGroup m ℂ) :=
  (⟨rfl⟩ : Topology.IsInducing (Subtype.val : _ → Matrix m m ℂ)).secondCountableTopology

/-- **Bhatia–Davis variance inequality** (Section 4.1, Eq. 35): for a real-valued random variable
$X$ taking values almost everywhere in $[a, b]$,
$\mathrm{Var}[X] \le (b - \mathbb{E}[X])(\mathbb{E}[X] - a)$. -/
theorem bhatiaDavis_variance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : ℝ} {X : Ω → ℝ}
    (h : ∀ᵐ ω ∂μ, X ω ∈ Icc a b) (hX : AEMeasurable X μ) :
    ProbabilityTheory.variance X μ ≤ (b - ∫ ω, X ω ∂μ) * ((∫ ω, X ω ∂μ) - a) :=
  ProbabilityTheory.variance_le_sub_mul_sub h hX

private lemma isPureStateMatrix_bipartiteUnitaryConj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (UA : Matrix.unitaryGroup m ℂ) (UB : Matrix.unitaryGroup n ℂ)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : IsPureStateMatrix ρ) :
    IsPureStateMatrix (bipartiteUnitaryConj UA UB ρ) := by
  let U : Matrix.unitaryGroup (m × n) ℂ := ⟨UA.1 ⊗ₖ UB.1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, show UA.1 * UA.1ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp UA.2,
      show UB.1 * UB.1ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp UB.2, Matrix.one_kronecker_one]⟩
  simpa [bipartiteUnitaryConj_def, unitaryConj_def] using hρ.unitaryConj U

private lemma isPureStateMatrix_reindex_qubitSplit_symm {nA nB : ℕ}
    {ρ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ}
    (hρ : IsPureStateMatrix ρ) :
    IsPureStateMatrix
      (Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm ρ) := by
  let e := (qubitSplitEquiv nA nB).symm
  refine ⟨hρ.1.submatrix e.symm, ?_, ?_⟩
  · change Matrix.reindex e e ρ * Matrix.reindex e e ρ = Matrix.reindex e e ρ
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ e.symm, hρ.2.1]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp e.symm fun x ↦ ρ x x).trans hρ.2.2

private lemma bipartiteStabilizerEntropy_mem_Icc {nA nB : ℕ}
    {ρ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ}
    (hρ : IsPureStateMatrix ρ) :
    bipartiteStabilizerEntropy nA nB ρ ∈ Icc (0 : ℝ) 1 := by
  have hρ' := isPureStateMatrix_reindex_qubitSplit_symm hρ
  rw [bipartiteStabilizerEntropy_def]
  exact ⟨hρ'.linearStabilizerEntropy_nonneg, hρ'.linearStabilizerEntropy_lt_one.le⟩

private lemma continuous_bipartiteStabilizerEntropy_conj {nA nB : ℕ}
    (ρ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ) :
    Continuous (fun p : Matrix.unitaryGroup (QubitIdx nA) ℂ ×
        Matrix.unitaryGroup (QubitIdx nB) ℂ ↦
      bipartiteStabilizerEntropy nA nB (bipartiteUnitaryConj p.1 p.2 ρ)) :=
  (continuous_linearStabilizerEntropy.comp (continuous_matrix fun _ _ ↦
    (continuous_bipartiteUnitaryConj ρ).matrix_elem _ _)).congr fun _ ↦
    (bipartiteStabilizerEntropy_def nA nB _).symm

/-- **Repaired Eq. (36) variance bound** (Section 4.1, line 640): for any bipartite pure state
$\rho$, under the product Haar measure on $\mathrm{U}(d_A) \times \mathrm{U}(d_B)$,
$\mathrm{Var}[M_{\mathrm{lin}}((U_A \otimes U_B)\rho(U_A \otimes U_B)^\dagger)] \le
\bar{M}(\rho)(1 - \bar{M}(\rho))$. -/
theorem variance_bipartiteStabilizerEntropy_le_Mbar_mul_one_sub {nA nB : ℕ}
    {ρ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ}
    (hρ : IsPureStateMatrix ρ) :
    ProbabilityTheory.variance
        (fun p : Matrix.unitaryGroup (QubitIdx nA) ℂ × Matrix.unitaryGroup (QubitIdx nB) ℂ ↦
          bipartiteStabilizerEntropy nA nB (bipartiteUnitaryConj p.1 p.2 ρ))
        ((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
          (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))) ≤
      schmidtOrbitAvgM ρ * (1 - schmidtOrbitAvgM ρ) := by
  let _ := scUnitary (QubitIdx nA); let _ := scUnitary (QubitIdx nB)
  let μ := (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
    (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))
  have h := bhatiaDavis_variance_le (μ := μ)
    (Filter.Eventually.of_forall fun p ↦
      bipartiteStabilizerEntropy_mem_Icc (isPureStateMatrix_bipartiteUnitaryConj p.1 p.2 hρ))
    (continuous_bipartiteStabilizerEntropy_conj ρ).aemeasurable
  rwa [show (∫ p : Matrix.unitaryGroup (QubitIdx nA) ℂ × Matrix.unitaryGroup (QubitIdx nB) ℂ,
      bipartiteStabilizerEntropy nA nB (bipartiteUnitaryConj p.1 p.2 ρ) ∂μ) =
    schmidtOrbitAvgM ρ by rw [schmidtOrbitAvgM_def, schmidtOrbitAvg_def], sub_zero, mul_comm] at h

private lemma schmidtOrbitAvgM_mem_Icc {nA nB : ℕ}
    {ρ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ}
    (hρ : IsPureStateMatrix ρ) :
    schmidtOrbitAvgM ρ ∈ Icc (0 : ℝ) 1 := by
  let _ := scUnitary (QubitIdx nA); let _ := scUnitary (QubitIdx nB)
  have hX_bd : ∀ p : Matrix.unitaryGroup (QubitIdx nA) ℂ × Matrix.unitaryGroup (QubitIdx nB) ℂ,
      bipartiteStabilizerEntropy nA nB (bipartiteUnitaryConj p.1 p.2 ρ) ∈ Icc (0 : ℝ) 1 :=
    fun p ↦ bipartiteStabilizerEntropy_mem_Icc (isPureStateMatrix_bipartiteUnitaryConj p.1 p.2 hρ)
  rw [schmidtOrbitAvgM_def, schmidtOrbitAvg_def]
  exact ⟨integral_nonneg fun p ↦ (hX_bd p).1, (integral_mono
    ((continuous_bipartiteStabilizerEntropy_conj ρ).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (integrable_const 1) fun p ↦ (hX_bd p).2).trans_eq (by simp)⟩

private lemma simplex_moment_bounds_local {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    0 ≤ ∑ i, lam i ^ 2 ∧ ∑ i, lam i ^ 2 ≤ 1 ∧ 0 ≤ ∑ i, lam i ^ 3 ∧
    ∑ i, lam i ^ 3 ≤ 1 ∧ 0 ≤ ∑ i, lam i ^ 4 ∧ ∑ i, lam i ^ 4 ≤ 1 := by
  have hle1 (i : ι) : lam i ≤ 1 :=
    hsum ▸ Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
  have hpow (k : ℕ) : 0 ≤ ∑ i, lam i ^ (k + 1) ∧ ∑ i, lam i ^ (k + 1) ≤ 1 :=
    ⟨Finset.sum_nonneg fun i _ ↦ pow_nonneg (hnonneg i) _, hsum ▸ Finset.sum_le_sum fun i _ ↦ by
      rw [pow_succ']; exact mul_le_of_le_one_right (hnonneg i) (pow_le_one₀ (hnonneg i) (hle1 i))⟩
  exact ⟨(hpow 1).1, (hpow 1).2, (hpow 2).1, (hpow 2).2, (hpow 3).1, (hpow 3).2⟩

private lemma two_qubitIdx_sum_pow_three_four_local {lam : QubitIdx 1 → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    let e : ℝ := 1 - ∑ i, lam i ^ 2
    0 ≤ e ∧ e ≤ 1 / 2 ∧
    (∑ i, lam i ^ 3) = 1 - (3 / 2) * e ∧ (∑ i, lam i ^ 4) = 1 - 2 * e + (1 / 2) * e ^ 2 := by
  let eqv : QubitIdx 1 ≃ Fin 2 := ⟨fun x ↦ x 0, fun b _ ↦ b,
    fun _ ↦ funext fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
  have hsum_eq (f : QubitIdx 1 → ℝ) : ∑ i : QubitIdx 1, f i = f (fun _ ↦ 0) + f (fun _ ↦ 1) :=
    (Fintype.sum_equiv eqv _ (fun b ↦ f (fun _ ↦ b)) fun _ ↦ by
      congr 1; funext i; fin_cases i; rfl).trans (Fin.sum_univ_two _)
  set a : ℝ := lam (fun _ ↦ 0); set b : ℝ := lam (fun _ ↦ 1)
  have ha0 : 0 ≤ a := hnonneg _; have hb0 : 0 ≤ b := hnonneg _
  have hba : b = 1 - a := by have h' := hsum; rw [hsum_eq] at h'; change a + b = 1 at h'; linarith
  have he_eq : 1 - ∑ i, lam i ^ 2 = 2 * a * (1 - a) := by
    rw [hsum_eq]; change 1 - (a ^ 2 + b ^ 2) = _; rw [hba]; ring
  refine ⟨by rw [he_eq]; nlinarith, by rw [he_eq]; nlinarith [sq_nonneg (2 * a - 1)],
    by rw [he_eq, hsum_eq]; change a ^ 3 + b ^ 3 = _; rw [hba]; ring,
    by rw [he_eq, hsum_eq]; change a ^ 4 + b ^ 4 = _; rw [hba]; ring⟩

private lemma one_sub_schmidtRef_two_alg (dB e : ℝ)
    (hdB0 : dB ≠ 0) (hdB3m : dB - 3 ≠ 0) (hdB3p : dB + 3 ≠ 0) :
    1 - (schmidtAlpha 2 dB + schmidtBeta 2 dB * e + schmidtGamma 2 dB * e ^ 2 +
        schmidtDelta 2 dB * (1 - (3 / 2) * e) +
        schmidtMu 2 dB * (1 - 2 * e + (1 / 2) * e ^ 2)) =
      (16 * dB + 24 * dB * e ^ 2 - 24 * dB * e + 60 * e ^ 2) / (5 * dB * (dB + 3)) := by
  rw [schmidtAlpha_def, schmidtBeta_def, schmidtGamma_def, schmidtDelta_def, schmidtMu_def,
    show (2 : ℝ) ^ 2 - 9 = -5 by norm_num, show dB ^ 2 - 9 = (dB - 3) * (dB + 3) by ring]
  field_simp [hdB0, hdB3m, hdB3p]; ring

private lemma one_sub_appH_upper_alg (dA dB : ℝ) (hdA0 : dA ≠ 0) (hdB0 : dB ≠ 0)
    (hdA3m : dA - 3 ≠ 0) (hdB3m : dB - 3 ≠ 0) (hdA3p : dA + 3 ≠ 0) (hdB3p : dB + 3 ≠ 0) :
    (1 - schmidtAlpha'' dA dB) + schmidtGamma'' dA dB - schmidtDelta dA dB =
      16 * (dA * dB + 9) / ((dA ^ 2 - 9) * (dB ^ 2 - 9)) := by
  rw [schmidtAlpha''_def, schmidtGamma''_def, schmidtDelta_def,
    show dA ^ 2 - 9 = (dA - 3) * (dA + 3) by ring,
    show dB ^ 2 - 9 = (dB - 3) * (dB + 3) by ring]
  field_simp [hdA0, hdB0, hdA3m, hdB3m, hdA3p, hdB3p]; ring

private lemma two_pow_sub_three_ne_zero_conc (n : ℕ) : (2 : ℝ) ^ n - 3 ≠ 0 := fun h ↦ by
  have hnat : (2 : ℕ) ^ n = 3 :=
    Nat.cast_injective (by simpa using sub_eq_zero.mp h : ((2 ^ n : ℕ) : ℝ) = 3)
  cases n with
  | zero => norm_num at hnat
  | succ k => have := dvd_pow_self 2 (Nat.succ_ne_zero k); omega

private lemma le_of_qubitIdx_embedding {nA nB : ℕ} (ι : QubitIdx nA ↪ QubitIdx nB) : nA ≤ nB :=
  (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by
    simpa [card_qubitIdx] using Fintype.card_le_of_injective ι ι.injective)

private lemma four_le_two_pow_of_two_le {n : ℕ} (hn : 2 ≤ n) : (4 : ℝ) ≤ (2 : ℝ) ^ n :=
  (show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hn

/-- **Eq. (37) variance bound** (Section 4.1, line 645): for all $n_A, n_B \ge 1$, any embedding
$\iota : \mathrm{QubitIdx}\,n_A \hookrightarrow \mathrm{QubitIdx}\,n_B$, and any normalized
Schmidt spectrum $\lambda$,
$\mathrm{Var}_{U_A, U_B}[M_{\mathrm{lin}}((U_A \otimes U_B)\psi^{\boldsymbol{\lambda}}
(U_A \otimes U_B)^\dagger)] \le \frac{16\,d_A^3\,d_B^3}{(d_A^2 - 9)^2 (d_B^2 - 9)^2}$. -/
theorem variance_bipartiteStabilizerEntropy_schmidtRef_le {nA nB : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (ι : QubitIdx nA ↪ QubitIdx nB)
    {lam : QubitIdx nA → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    ProbabilityTheory.variance
        (fun p : Matrix.unitaryGroup (QubitIdx nA) ℂ × Matrix.unitaryGroup (QubitIdx nB) ℂ ↦
          bipartiteStabilizerEntropy nA nB (bipartiteUnitaryConj p.1 p.2 (schmidtRefState ι lam)))
        ((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
          (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))) ≤
      16 * dA ^ 3 * dB ^ 3 / ((dA ^ 2 - 9) ^ 2 * (dB ^ 2 - 9) ^ 2) := by
  intro dA dB; let ρ₀ := schmidtRefState ι lam
  have hρ₀ : IsPureStateMatrix ρ₀ := isPureStateMatrix_schmidtRefState ι hnonneg hsum
  have hvar_bd := variance_bipartiteStabilizerEntropy_le_Mbar_mul_one_sub hρ₀
  obtain ⟨hM0, hM1⟩ := schmidtOrbitAvgM_mem_Icc hρ₀
  have hmul_le : schmidtOrbitAvgM ρ₀ * (1 - schmidtOrbitAvgM ρ₀) ≤ 1 - schmidtOrbitAvgM ρ₀ := by
    nlinarith
  by_cases hnA1 : nA = 1
  · subst hnA1
    by_cases hnB1 : nB = 1
    · subst hnB1; refine hvar_bd.trans ((show schmidtOrbitAvgM ρ₀ * (1 - schmidtOrbitAvgM ρ₀) ≤
        1 / 4 by nlinarith [sq_nonneg (schmidtOrbitAvgM ρ₀ - 1 / 2)]).trans
          (by dsimp [dA, dB]; norm_num))
    · have hdB4 : 4 ≤ dB := four_le_two_pow_of_two_le (by omega)
      obtain ⟨he0, he1, hs3, hs4⟩ := two_qubitIdx_sum_pow_three_four_local hnonneg hsum
      rw [← linearEntanglementEntropy_schmidtRefState ι hnonneg] at he0 he1 hs3 hs4
      set e := linearEntanglementEntropy ρ₀
      have h1M : 1 - schmidtOrbitAvgM ρ₀ =
          (16 * dB + 24 * dB * e ^ 2 - 24 * dB * e + 60 * e ^ 2) / (5 * dB * (dB + 3)) := by
        rw [schmidtOrbitAvgM_schmidtRef ι hnonneg hsum, hs3, hs4]; simp only [pow_one]
        exact one_sub_schmidtRef_two_alg dB e (by positivity)
          (two_pow_sub_three_ne_zero_conc nB) (by positivity)
      have hnum_le : 16 * dB + 24 * dB * e ^ 2 - 24 * dB * e + 60 * e ^ 2 ≤ 16 * dB + 15 := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 24 * dB * e)
          (by linarith : e - 1 ≤ 0), show 60 * e ^ 2 ≤ 15 by nlinarith]
      have hden_pos : 0 < 5 * dB * (dB + 3) := by positivity
      have hfrac2 : (16 * dB + 15) / (5 * dB * (dB + 3)) ≤
          16 * dA ^ 3 * dB ^ 3 / ((dA ^ 2 - 9) ^ 2 * (dB ^ 2 - 9) ^ 2) := by
        have hB9 : 0 < dB ^ 2 - 9 := by nlinarith
        rw [show dA = 2 by dsimp [dA]; norm_num, div_le_div_iff₀ hden_pos (by positivity),
          show ((2 : ℝ) ^ 2 - 9) ^ 2 = 25 by norm_num]
        have hpoly : 5 * (16 * dB + 15) * (dB - 3) ^ 2 * (dB + 3) ≤ 128 * dB ^ 4 := by
          nlinarith [sq_nonneg (dB - 4), sq_nonneg dB]
        linarith [mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ 5 * (dB + 3))]
      exact hvar_bd.trans (hmul_le.trans
        ((h1M ▸ div_le_div_of_nonneg_right hnum_le hden_pos.le).trans hfrac2))
  · have hnA2 : 2 ≤ nA := by omega
    have hdA4 : 4 ≤ dA := four_le_two_pow_of_two_le hnA2
    have hdB4 : 4 ≤ dB := four_le_two_pow_of_two_le (le_trans hnA2 (le_of_qubitIdx_embedding ι))
    have hA9 : 0 < dA ^ 2 - 9 := (by nlinarith); have hB9 : 0 < dB ^ 2 - 9 := by nlinarith
    obtain ⟨hs20, _, _, hs31, hs40, _⟩ := simplex_moment_bounds_local hnonneg hsum
    have hδ_neg : 0 ≤ -schmidtDelta dA dB := by
      rw [schmidtDelta_def, neg_neg]; have : 0 ≤ dA ^ 2 + dA * dB + dB ^ 2 - 9 := by nlinarith
      positivity
    have h1M_le : 1 - schmidtOrbitAvgM ρ₀ ≤
        (1 - schmidtAlpha'' dA dB) + schmidtGamma'' dA dB - schmidtDelta dA dB := by
      rw [schmidtOrbitAvgM_schmidtRef_appH ι hnonneg hsum]
      linarith [mul_nonneg (show 0 ≤ schmidtBeta'' dA dB by rw [schmidtBeta''_def]; positivity)
          hs20,
        mul_nonneg (show 0 ≤ schmidtMu dA dB by rw [schmidtMu_def]; positivity) hs40,
        mul_le_of_le_one_right
          (show 0 ≤ schmidtGamma'' dA dB by rw [schmidtGamma''_def]; positivity)
          (show (∑ i, lam i ^ 2) ^ 2 ≤ 1 by nlinarith),
        mul_le_of_le_one_right hδ_neg hs31]
    have hcmp : 16 * (dA * dB + 9) / ((dA ^ 2 - 9) * (dB ^ 2 - 9)) ≤
        16 * dA ^ 3 * dB ^ 3 / ((dA ^ 2 - 9) ^ 2 * (dB ^ 2 - 9) ^ 2) := by
      rw [div_le_div_iff₀ (mul_pos hA9 hB9) (by positivity)]
      have hdiff : dA ^ 3 * dB ^ 3 - (dA * dB + 9) * (dA ^ 2 - 9) * (dB ^ 2 - 9) =
          9 * dA * dB * ((dA - dB) ^ 2 + dA * dB - 9) + 81 * (dA ^ 2 + dB ^ 2 - 9) := by ring
      have hpoly : (dA * dB + 9) * (dA ^ 2 - 9) * (dB ^ 2 - 9) ≤ dA ^ 3 * dB ^ 3 := by
        nlinarith [sq_nonneg (dA - dB), show 0 ≤ 9 * dA * dB by positivity]
      linarith [mul_le_mul_of_nonneg_left hpoly
        (by positivity : 0 ≤ 16 * ((dA ^ 2 - 9) * (dB ^ 2 - 9)))]
    rw [← one_sub_appH_upper_alg dA dB (by positivity) (by positivity)
      (two_pow_sub_three_ne_zero_conc nA) (two_pow_sub_three_ne_zero_conc nB)
      (by positivity) (by positivity)] at hcmp
    exact hvar_bd.trans (hmul_le.trans (h1M_le.trans hcmp))

private lemma schmidt_two_sub_alg (dB e s3 s4 : ℝ)
    (hdB0 : dB ≠ 0) (hdB3m : dB - 3 ≠ 0) (hdB3p : dB + 3 ≠ 0) :
    -schmidtGamma 4 dB - schmidtBeta 4 dB =
      12 * (-2 * dB ^ 2 + 20 * dB + 42) / (4 * 7 * dB * (dB ^ 2 - 9)) ∧
    (1 - schmidtAlpha 4 dB) + (-schmidtDelta 4 dB) = 8 * (5 * dB + 6) / (7 * (dB ^ 2 - 9)) ∧
    1 - (schmidtAlpha 4 dB + schmidtBeta 4 dB * e + schmidtGamma 4 dB * e ^ 2 +
        schmidtDelta 4 dB * s3 + schmidtMu 4 dB * s4) =
      (1 - schmidtAlpha 4 dB) + e * ((-schmidtGamma 4 dB) * e - schmidtBeta 4 dB) +
        (-schmidtDelta 4 dB) * s3 - schmidtMu 4 dB * s4 := by
  refine ⟨?_, ?_, by ring⟩
  · rw [schmidtGamma_def, schmidtBeta_def, show (4 : ℝ) ^ 2 - 9 = 7 by norm_num,
      show dB ^ 2 - 9 = (dB - 3) * (dB + 3) by ring]; field_simp [hdB0, hdB3m, hdB3p]; ring
  · rw [schmidtAlpha_def, schmidtDelta_def, show (4 : ℝ) ^ 2 - 9 = 7 by norm_num,
      show dB ^ 2 - 9 = (dB - 3) * (dB + 3) by ring]; field_simp [hdB0, hdB3m, hdB3p]; ring

/-- **$O(1/d)$ variance bound** (Section 4.1, line 645): for all $n_A, n_B \ge 2$, any embedding
$\iota : \mathrm{QubitIdx}\,n_A \hookrightarrow \mathrm{QubitIdx}\,n_B$, and any normalized
Schmidt spectrum $\lambda$,
$\mathrm{Var}_{U_A, U_B}[M_{\mathrm{lin}}((U_A \otimes U_B)\psi^{\boldsymbol{\lambda}}
(U_A \otimes U_B)^\dagger)] \le \frac{36}{d_A d_B}$. -/
theorem variance_bipartiteStabilizerEntropy_schmidtRef_le_inv_dim {nA nB : ℕ}
    (hnA : 2 ≤ nA) (hnB : 2 ≤ nB) (ι : QubitIdx nA ↪ QubitIdx nB)
    {lam : QubitIdx nA → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    ProbabilityTheory.variance
        (fun p : Matrix.unitaryGroup (QubitIdx nA) ℂ × Matrix.unitaryGroup (QubitIdx nB) ℂ ↦
          bipartiteStabilizerEntropy nA nB (bipartiteUnitaryConj p.1 p.2 (schmidtRefState ι lam)))
        ((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
          (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))) ≤
      36 / (dA * dB) := by
  intro dA dB; let ρ₀ := schmidtRefState ι lam
  have hρ₀ : IsPureStateMatrix ρ₀ := isPureStateMatrix_schmidtRefState ι hnonneg hsum
  have hvar_bd := variance_bipartiteStabilizerEntropy_le_Mbar_mul_one_sub hρ₀
  obtain ⟨hM0, hM1⟩ := schmidtOrbitAvgM_mem_Icc hρ₀
  have hdAB_pos : 0 < dA * dB := by positivity
  by_cases hsmall : dA * dB ≤ 144
  · exact hvar_bd.trans ((show schmidtOrbitAvgM ρ₀ * (1 - schmidtOrbitAvgM ρ₀) ≤ 1 / 4 by
      nlinarith [sq_nonneg (schmidtOrbitAvgM ρ₀ - 1 / 2)]).trans
      ((div_le_div_iff₀ (by norm_num) hdAB_pos).mpr (by linarith)))
  · have hlarge : 144 < dA * dB := not_le.mp hsmall
    by_cases hnA3 : 3 ≤ nA
    · have hdA8 : (2 : ℝ) ^ 3 ≤ dA := pow_le_pow_right₀ (by norm_num) hnA3
      have hdB8 : (2 : ℝ) ^ 3 ≤ dB :=
        pow_le_pow_right₀ (by norm_num) (le_trans hnA3 (le_of_qubitIdx_embedding ι))
      have hprod : (55 / 64 : ℝ) ^ 2 * (dA ^ 2 * dB ^ 2) ≤ (dA ^ 2 - 9) * (dB ^ 2 - 9) := by
        nlinarith [show (55 / 64 : ℝ) * dA ^ 2 ≤ dA ^ 2 - 9 by nlinarith,
          show (55 / 64 : ℝ) * dB ^ 2 ≤ dB ^ 2 - 9 by nlinarith]
      have hden_le : (55 / 64 : ℝ) ^ 4 * (dA ^ 4 * dB ^ 4) ≤
          (dA ^ 2 - 9) ^ 2 * (dB ^ 2 - 9) ^ 2 := by
        nlinarith [hprod, show 0 ≤ (55 / 64 : ℝ) ^ 2 * (dA ^ 2 * dB ^ 2) by positivity]
      refine (variance_bipartiteStabilizerEntropy_schmidtRef_le (by omega) (by omega) ι hnonneg
        hsum).trans ?_
      rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hden_le) hdAB_pos]
      nlinarith [show 0 ≤ dA ^ 4 * dB ^ 4 by positivity,
        show (16 : ℝ) ≤ 36 * (55 / 64 : ℝ) ^ 4 by norm_num]
    · have hnA2 : nA = 2 := by omega
      subst hnA2
      have hdA4 : dA = 4 := by dsimp [dA]; norm_num
      have hdB36 : 36 < dB := by rw [hdA4] at hlarge; linarith
      have hB9 : 0 < dB ^ 2 - 9 := by nlinarith
      obtain ⟨_, _, _, hs31, hs40, _⟩ := simplex_moment_bounds_local hnonneg hsum
      set e := linearEntanglementEntropy ρ₀; set s3 := ∑ i, lam i ^ 3; set s4 := ∑ i, lam i ^ 4
      have ⟨he0, he1⟩ : 0 ≤ e ∧ e ≤ 1 := by
        dsimp only [e, ρ₀]; rw [linearEntanglementEntropy_schmidtRefState ι hnonneg]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨hgb, had, hdecomp⟩ :=
        schmidt_two_sub_alg dB e s3 s4 (by positivity) (by linarith) (by linarith)
      have hγ_nn : 0 ≤ -schmidtGamma 4 dB := by rw [schmidtGamma_def, neg_neg]; positivity
      have hgb_nonpos : -schmidtGamma 4 dB - schmidtBeta 4 dB ≤ 0 := by
        rw [hgb]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (dB - 10)])
          (by positivity)
      have he_term : e * ((-schmidtGamma 4 dB) * e - schmidtBeta 4 dB) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos he0 (by nlinarith)
      have hδ_nn : 0 ≤ -schmidtDelta 4 dB := by
        rw [schmidtDelta_def, neg_neg]; exact div_nonneg (by nlinarith) (by nlinarith)
      have h1M : 1 - schmidtOrbitAvgM ρ₀ ≤ 8 * (5 * dB + 6) / (7 * (dB ^ 2 - 9)) := by
        rw [schmidtOrbitAvgM_schmidtRef ι hnonneg hsum, show (2 : ℝ) ^ 2 = 4 by norm_num]
        change 1 - (schmidtAlpha 4 dB + schmidtBeta 4 dB * e + schmidtGamma 4 dB * e ^ 2 +
          schmidtDelta 4 dB * s3 + schmidtMu 4 dB * s4) ≤ _
        rw [hdecomp, ← had]
        linarith [mul_nonneg (show 0 ≤ schmidtMu 4 dB by rw [schmidtMu_def]; positivity) hs40,
          mul_le_of_le_one_right hδ_nn hs31]
      have hrat : 8 * (5 * dB + 6) / (7 * (dB ^ 2 - 9)) ≤ 36 / (dA * dB) := by
        rw [hdA4, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      exact hvar_bd.trans ((show schmidtOrbitAvgM ρ₀ * (1 - schmidtOrbitAvgM ρ₀) ≤
        1 - schmidtOrbitAvgM ρ₀ by nlinarith).trans (h1M.trans hrat))

private lemma haarProd_bipartite_chebyshev {nA nB : ℕ}
    {ρ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ}
    (hρ : IsPureStateMatrix ρ) {ε : ℝ} (hε : 0 < ε) :
    ((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
      (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))).real
        {p | ε ≤ |bipartiteStabilizerEntropy nA nB (bipartiteUnitaryConj p.1 p.2 ρ) -
          schmidtOrbitAvgM ρ|} ≤
      ProbabilityTheory.variance
        (fun p : Matrix.unitaryGroup (QubitIdx nA) ℂ × Matrix.unitaryGroup (QubitIdx nB) ℂ ↦
          bipartiteStabilizerEntropy nA nB (bipartiteUnitaryConj p.1 p.2 ρ))
        ((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
          (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))) / ε ^ 2 := by
  let _ := scUnitary (QubitIdx nA); let _ := scUnitary (QubitIdx nB)
  let μ := (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
    (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))
  let X : Matrix.unitaryGroup (QubitIdx nA) ℂ × Matrix.unitaryGroup (QubitIdx nB) ℂ → ℝ :=
    fun p ↦ bipartiteStabilizerEntropy nA nB (bipartiteUnitaryConj p.1 p.2 ρ)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq
    (memLp_of_bounded (a := 0) (b := 1) (μ := μ) (f := X)
      (Filter.Eventually.of_forall fun p ↦
        bipartiteStabilizerEntropy_mem_Icc (isPureStateMatrix_bipartiteUnitaryConj p.1 p.2 hρ))
      (continuous_bipartiteStabilizerEntropy_conj ρ).aestronglyMeasurable 2) hε
  rw [show ∫ p, X p ∂μ = schmidtOrbitAvgM ρ by rw [schmidtOrbitAvgM_def, schmidtOrbitAvg_def]]
    at hcheb
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _)))

/-- **Eq. (38) Chebyshev typicality on Schmidt orbits** (Section 4.1, line 651): for
$n_A, n_B \ge 1$ and $\varepsilon > 0$,
$\Pr_{U_A, U_B}(|M_{\mathrm{lin}} - \bar{M}| \ge \varepsilon) \le
\frac{16 d_A^3 d_B^3}{(d_A^2 - 9)^2 (d_B^2 - 9)^2 \varepsilon^2}$. -/
theorem haarProd_abs_bipartiteStabilizerEntropy_sub_avgM_ge_le {nA nB : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (ι : QubitIdx nA ↪ QubitIdx nB)
    {lam : QubitIdx nA → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    {ε : ℝ} (hε : 0 < ε) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    ((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
      (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))).real
        {p | ε ≤ |bipartiteStabilizerEntropy nA nB
            (bipartiteUnitaryConj p.1 p.2 (schmidtRefState ι lam)) -
          schmidtOrbitAvgM (schmidtRefState ι lam)|} ≤
      16 * dA ^ 3 * dB ^ 3 / ((dA ^ 2 - 9) ^ 2 * (dB ^ 2 - 9) ^ 2 * ε ^ 2) := by
  intro dA dB; exact (haarProd_bipartite_chebyshev
    (isPureStateMatrix_schmidtRefState ι hnonneg hsum) hε).trans ((div_le_div_of_nonneg_right
      (variance_bipartiteStabilizerEntropy_schmidtRef_le hnA hnB ι hnonneg hsum)
      (sq_nonneg ε)).trans_eq (div_div _ _ _))

/-- **$O(1/(d \varepsilon^2))$ Chebyshev typicality on Schmidt orbits** (Section 4.1, Eq. 38):
for $n_A, n_B \ge 2$ and $\varepsilon > 0$,
$\Pr_{U_A, U_B}(|M_{\mathrm{lin}} - \bar{M}| \ge \varepsilon) \le
\frac{36}{d_A d_B \varepsilon^2}$. -/
theorem haarProd_abs_bipartiteStabilizerEntropy_sub_avgM_ge_le_inv_dim {nA nB : ℕ}
    (hnA : 2 ≤ nA) (hnB : 2 ≤ nB) (ι : QubitIdx nA ↪ QubitIdx nB)
    {lam : QubitIdx nA → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    {ε : ℝ} (hε : 0 < ε) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    ((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
      (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))).real
        {p | ε ≤ |bipartiteStabilizerEntropy nA nB
            (bipartiteUnitaryConj p.1 p.2 (schmidtRefState ι lam)) -
          schmidtOrbitAvgM (schmidtRefState ι lam)|} ≤
      36 / (dA * dB * ε ^ 2) := by
  intro dA dB; exact (haarProd_bipartite_chebyshev
    (isPureStateMatrix_schmidtRefState ι hnonneg hsum) hε).trans ((div_le_div_of_nonneg_right
      (variance_bipartiteStabilizerEntropy_schmidtRef_le_inv_dim hnA hnB ι hnonneg hsum)
      (sq_nonneg ε)).trans_eq (div_div _ _ _))

/-! ### Part 2: Lévy Normal Families, Bridge to `MeasureTheory.IsLevyFamily`, Median-to-Mean,
and Milman Product Theorem -/

/-- The Lévy concentration function
$\alpha_{(X, d, \mu)}(r) = \sup\{1 - \mu(A_r) \mid A \subseteq X,\ \mu(A) \ge 1/2\}$
(Section 4.1, line 662). -/
@[nolint defsWithUnderscore]
noncomputable def levyConcentrationFunc {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) : ℝ :=
  sSup {1 - μ.real (Metric.thickening r A) | (A : Set X) (_ : 1 / 2 ≤ μ.real A)}

/-- Definitional unfolding of `levyConcentrationFunc`. -/
theorem levyConcentrationFunc_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) :
    levyConcentrationFunc μ r = sSup
      {1 - μ.real (Metric.thickening r A) | (A : Set X) (_ : 1 / 2 ≤ μ.real A)} := by rfl

private lemma levyConcentrationFunc_set_nonempty_bddAbove {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (r : ℝ) :
    {1 - μ.real (Metric.thickening r A) | (A : Set X) (_ : 1 / 2 ≤ μ.real A)}.Nonempty ∧
    BddAbove {1 - μ.real (Metric.thickening r A) | (A : Set X) (_ : 1 / 2 ≤ μ.real A)} :=
  ⟨⟨1 - μ.real (Metric.thickening r Set.univ), Set.univ, by rw [probReal_univ]; norm_num, rfl⟩,
    ⟨1, fun _ ⟨A, _, h⟩ ↦
      h ▸ by linarith [measureReal_nonneg (μ := μ) (s := Metric.thickening r A)]⟩⟩

/-- Nonnegativity of `levyConcentrationFunc` for probability measures. -/
theorem levyConcentrationFunc_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (r : ℝ) :
    0 ≤ levyConcentrationFunc μ r := by
  obtain ⟨⟨_, A, hA, rfl⟩, hbdd⟩ := levyConcentrationFunc_set_nonempty_bddAbove μ r
  exact (sub_nonneg.mpr (measureReal_le_one (μ := μ) (s := Metric.thickening r A))).trans
    (levyConcentrationFunc_def μ r ▸ le_csSup hbdd ⟨A, hA, rfl⟩)

/-- For any subset $A$ with $\mu(A) \ge 1/2$, $\mu((A_r)^c) \le \alpha_\mu(r)$. -/
theorem measureReal_thickening_compl_le_levyConcentrationFunc {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (r : ℝ) {A : Set X} (hA : 1 / 2 ≤ μ.real A) :
    μ.real (Metric.thickening r A)ᶜ ≤ levyConcentrationFunc μ r := by
  rw [levyConcentrationFunc_def, probReal_compl_eq_one_sub Metric.isOpen_thickening.measurableSet]
  exact le_csSup (levyConcentrationFunc_set_nonempty_bddAbove μ r).2 ⟨A, hA, rfl⟩

/-- Upper bound introduction criterion for `levyConcentrationFunc`. -/
theorem levyConcentrationFunc_le_of_forall {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (r c : ℝ)
    (h : ∀ A : Set X, 1 / 2 ≤ μ.real A → 1 - μ.real (Metric.thickening r A) ≤ c) :
    levyConcentrationFunc μ r ≤ c :=
  levyConcentrationFunc_def μ r ▸
    csSup_le (levyConcentrationFunc_set_nonempty_bddAbove μ r).1 fun _ ⟨A, hA, ha⟩ ↦ ha ▸ h A hA

/-- Weighted normal Lévy family condition with dimension/scale sequence `w : ℕ → ℝ`:
$\alpha_{\mu_n}(r) \le C \exp(-c\,w(n)\,r^2)$ for all $n \in \mathbb{N}$ and $r \ge 0$. -/
@[nolint defsWithUnderscore]
def IsNormalLevyFamilyWith (w : ℕ → ℝ) {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] (μ : ∀ n, Measure (X n)) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ n, ∀ r ≥ 0, levyConcentrationFunc (μ n) r ≤ C * Real.exp (-c * w n * r ^ 2)

/-- Characterization of `IsNormalLevyFamilyWith`. -/
theorem isNormalLevyFamilyWith_iff {w : ℕ → ℝ} {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] {μ : ∀ n, Measure (X n)} :
    IsNormalLevyFamilyWith w μ ↔ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ n, ∀ r ≥ 0, levyConcentrationFunc (μ n) r ≤ C * Real.exp (-c * w n * r ^ 2) := by rfl

/-- Classical normal Lévy family with linear scale $w(n) = n$ (Section 4.1, Eq. 658):
$\alpha_{\mu_n}(r) \le C \exp(-c\,n\,r^2)$ for all $n \in \mathbb{N}$ and $r \ge 0$. -/
@[nolint defsWithUnderscore]
def IsNormalLevyFamily {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) : Prop :=
  IsNormalLevyFamilyWith (fun n ↦ (n : ℝ)) μ

/-- Characterization of `IsNormalLevyFamily`. -/
theorem isNormalLevyFamily_iff {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] {μ : ∀ n, Measure (X n)} :
    IsNormalLevyFamily μ ↔ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ n, ∀ r ≥ 0, levyConcentrationFunc (μ n) r ≤ C * Real.exp (-c * (n : ℝ) * r ^ 2) := by rfl

private lemma thickening_thickening_subset_local {X : Type*} [PseudoMetricSpace X]
    {r₁ r₂ : ℝ} (A : Set X) :
    Metric.thickening r₁ (Metric.thickening r₂ A) ⊆ Metric.thickening (r₁ + r₂) A := by
  intro x hx; obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨a, ha, hya⟩ := Metric.mem_thickening_iff.mp hy
  exact Metric.mem_thickening_iff.mpr ⟨a, ha, (dist_triangle x y a).trans_lt (add_lt_add hxy hya)⟩

private lemma subset_thickening_compl_compl {X : Type*} [PseudoMetricSpace X] (r : ℝ)
    (A : Set X) :
    A ⊆ (Metric.thickening r (Metric.thickening r A)ᶜ)ᶜ := fun a ha hmem ↦
  let ⟨_, hy, hay⟩ := Metric.mem_thickening_iff.mp hmem
  hy (Metric.mem_thickening_iff.mpr ⟨a, ha, by rwa [dist_comm]⟩)

/-- Any weighted normal Lévy family with $w(n) \to \infty$ is a Gromov–Shioya Lévy family
(`MeasureTheory.IsLevyFamily`). -/
theorem isLevyFamily_of_isNormalLevyFamilyWith {w : ℕ → ℝ} {X : ℕ → Type*}
    [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, OpensMeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (μ n)]
    (hlevy : IsNormalLevyFamilyWith w μ) (hw : Tendsto w atTop atTop) :
    MeasureTheory.IsLevyFamily μ := by
  rw [MeasureTheory.isLevyFamily_iff_forall_obsDiam]
  rcases hlevy with ⟨C, c, hC, hc, hbd⟩
  intro κ hκ
  let κ' : ℝ≥0∞ := min (κ / 2) (1 / 4)
  have hκ'0 : 0 < κ' := lt_min (ENNReal.div_pos hκ.ne' ENNReal.ofNat_ne_top) (by norm_num)
  have hκ'R : 0 < κ'.toReal :=
    ENNReal.toReal_pos hκ'0.ne' (ne_top_of_le_ne_top (by norm_num) (min_le_right _ _))
  refine ENNReal.tendsto_atTop_zero.mpr fun ε hε ↦ ?_
  let r : ℝ := (min ε 1).toReal / 2
  have hr_pos : 0 < r := half_pos (ENNReal.toReal_pos (lt_min hε zero_lt_one).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)))
  have hr_le : ENNReal.ofReal (2 * r) ≤ ε := by
    rw [show 2 * r = (min ε 1).toReal by dsimp [r]; ring, ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]; exact min_le_left _ _
  have hlim : Tendsto (fun n ↦ C * Real.exp (-c * w n * r ^ 2)) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp ((Tendsto.const_mul_atTop_of_neg
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (sq_pos_of_pos hr_pos)) hw).congr
      fun _ ↦ by ring)).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hκ'R))
  refine ⟨N, fun n hn ↦ (MeasureTheory.obsDiam_antitone (μ n)
    ((mul_le_mul_right (min_le_left _ _) 2).trans_eq
      (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top))).trans
    ((MeasureTheory.obsDiam_two_mul_le_separationDist₂ (μ n) hκ'0).trans
      ((MeasureTheory.separationDist₂_le fun A₀ _ hμ₀ A₁ _ hμ₁ ↦ ?_).trans hr_le))⟩
  have hconc_lt : levyConcentrationFunc (μ n) r < κ'.toReal :=
    (hbd n r hr_pos.le).trans_lt (hN n hn)
  have hA₀R : κ'.toReal ≤ (μ n).real A₀ := ENNReal.toReal_mono (measure_ne_top _ _) hμ₀
  have hA₁R : κ'.toReal ≤ (μ n).real A₁ := ENNReal.toReal_mono (measure_ne_top _ _) hμ₁
  have hhalf : 1 / 2 ≤ (μ n).real (Metric.thickening r A₀) := by
    by_contra hlt; push Not at hlt
    linarith [hA₀R.trans ((measureReal_mono (subset_thickening_compl_compl r A₀)).trans
      (measureReal_thickening_compl_le_levyConcentrationFunc (μ n) r (by
        rw [probReal_compl_eq_one_sub Metric.isOpen_thickening.measurableSet]; linarith)))]
  have h2r_compl : (μ n).real (Metric.thickening (2 * r) A₀)ᶜ < κ'.toReal :=
    (measureReal_mono (compl_subset_compl.mpr ((two_mul r).symm ▸
      thickening_thickening_subset_local A₀))).trans_lt
      ((measureReal_thickening_compl_le_levyConcentrationFunc (μ n) r hhalf).trans_lt hconc_lt)
  obtain ⟨_, hx₁T, hx₁A⟩ : (Metric.thickening (2 * r) A₀ ∩ A₁).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    linarith [hA₁R.trans (measureReal_mono (s₁ := A₁) (s₂ := (Metric.thickening (2 * r) A₀)ᶜ)
      fun x hx hmem ↦ (hemp.subset ⟨hmem, hx⟩).elim)]
  obtain ⟨_, hx₀A, hx₀x₁⟩ := Metric.mem_thickening_iff.mp hx₁T
  exact (MeasureTheory.setInfEdist_le_edist hx₀A hx₁A).trans
    (by rw [edist_dist, dist_comm]; exact ENNReal.ofReal_le_ofReal hx₀x₁.le)

/-- Any classical normal Lévy family is a `MeasureTheory.IsLevyFamily`. -/
theorem isLevyFamily_of_isNormalLevyFamily {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, OpensMeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (μ n)]
    (hlevy : IsNormalLevyFamily μ) :
    MeasureTheory.IsLevyFamily μ :=
  isLevyFamily_of_isNormalLevyFamilyWith hlevy tendsto_natCast_atTop_atTop

/-- Uniform spherical measures form a weighted normal Lévy family with weight
$w(n) = \dim_{\mathbb{R}}(E_n)$ and constants $C = 6$, $c = 1 / (128 \pi^2)$. -/
theorem isNormalLevyFamilyWith_uniformSphereMeasure (E : ℕ → Type*)
    [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
    (hdim : ∀ n, 2 ≤ Module.finrank ℝ (E n)) :
    IsNormalLevyFamilyWith (fun n ↦ (Module.finrank ℝ (E n) : ℝ))
      (fun n ↦ TauCeti.Probability.uniformSphereMeasure (E n)) := by
  refine ⟨6, 1 / (128 * Real.pi ^ 2), by norm_num, by positivity, fun n r hr ↦ ?_⟩
  let _ : Nontrivial (E n) :=
    Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by norm_num) (hdim n))
  refine levyConcentrationFunc_le_of_forall _ _ _ fun A hA ↦ ?_
  rw [← probReal_compl_eq_one_sub Metric.isOpen_thickening.measurableSet]
  exact (uniformSphereMeasure_thickening_compl_le (hdim n) hA hr).trans_eq (by congr 1; ring)

/-- Uniform spherical measures on spheres of dimension at least $n$ form a normal Lévy family. -/
theorem isNormalLevyFamily_uniformSphereMeasure (E : ℕ → Type*)
    [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
    (hdim : ∀ n, 2 ≤ Module.finrank ℝ (E n)) (hn : ∀ n, n ≤ Module.finrank ℝ (E n)) :
    IsNormalLevyFamily (fun n ↦ TauCeti.Probability.uniformSphereMeasure (E n)) := by
  obtain ⟨C, c, hC, hc, hbd⟩ := isNormalLevyFamilyWith_uniformSphereMeasure E hdim
  refine ⟨C, c, hC, hc, fun n r hr ↦ (hbd n r hr).trans ?_⟩
  have := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hn n) : (n : ℝ) ≤ _) hc.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg r])) hC.le

private lemma lipschitz_upper_tail {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {C k : ℝ} {L : ℝ≥0} (hL : 0 < (L : ℝ))
    {f : X → ℝ} (hf : LipschitzWith L f)
    (hlevy : ∀ r ≥ 0, ∀ A : Set X, 1 / 2 ≤ μ.real A →
      μ.real (Metric.thickening r A)ᶜ ≤ C * Real.exp (-k * r ^ 2))
    {m t : ℝ} (ht : 0 ≤ t) (hm : 1 / 2 ≤ μ.real {x | f x ≤ m}) :
    μ.real {x | m + t ≤ f x} ≤ C * Real.exp (-k * t ^ 2 / (L : ℝ) ^ 2) := by
  have hsub : {x | m + t ≤ f x} ⊆ (Metric.thickening (t / L) {x | f x ≤ m})ᶜ := by
    intro x hx hmem; obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp hmem
    linarith [show f a ≤ m from ha, show m + t ≤ f x from hx,
      (le_abs_self (f x - f a)).trans (by simpa [Real.dist_eq] using hf.dist_le_mul x a),
      (mul_lt_mul_of_pos_left hxa hL).trans_eq (mul_div_cancel₀ t hL.ne')]
  exact (measureReal_mono hsub).trans ((hlevy (t / L) (div_nonneg ht hL.le) _ hm).trans_eq
    (by congr 1; ring))

/-- **Median-to-mean Lipschitz concentration from Lévy thickening**: for any $L$-Lipschitz
integrable function $f$ on a probability metric space satisfying
$\mu((A_r)^c) \le C \exp(-k r^2)$ whenever $\mu(A) \ge 1/2$,
$\mu(|f - \mathbb{E}[f]| \ge \varepsilon) \le (2 C + e^{C^2 \pi}) \exp(-k \varepsilon^2 / (4 L^2))$.
-/
theorem lipschitz_mean_concentration_of_levyThickening {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {C k : ℝ} {L : ℝ≥0} (hC : 0 < C) (hk : 0 < k) (hL : 0 < L)
    {f : X → ℝ} (hf : LipschitzWith L f) (hf_int : Integrable f μ)
    (hlevy : ∀ r ≥ 0, ∀ A : Set X, 1 / 2 ≤ μ.real A →
      μ.real (Metric.thickening r A)ᶜ ≤ C * Real.exp (-k * r ^ 2))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {x | ε ≤ |f x - ∫ y, f y ∂μ|} ≤
      (2 * C + Real.exp (C ^ 2 * Real.pi)) * Real.exp (-k * ε ^ 2 / (4 * (L : ℝ) ^ 2)) := by
  have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr hL
  let g : X → ℝ := hf_int.aemeasurable.mk f
  have hnull_le (t : ℝ) : NullMeasurableSet {x | f x ≤ t} μ :=
    ⟨{x | g x ≤ t}, hf_int.aemeasurable.measurable_mk measurableSet_Iic,
      by filter_upwards [hf_int.aemeasurable.ae_eq_mk] with x hx; simp [g, hx]⟩
  let S : Set ℝ := {t : ℝ | 1 / 2 ≤ μ.real {x | f x ≤ t}}
  have hS_ne : S.Nonempty := by
    have hlim := tendsto_measure_iUnion_atTop (μ := μ) (s := fun n : ℕ ↦ {x | f x ≤ (n : ℝ)})
      (fun _ _ h _ (hx : f _ ≤ _) ↦ hx.trans (Nat.cast_le.mpr h))
    rw [eq_univ_of_forall fun x ↦ mem_iUnion.mpr (exists_nat_ge (f x)), measure_univ] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))).exists
    exact ⟨n, by
      rw [mem_ofPred_eq, measureReal_def, show (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞).toReal by norm_num]
      exact ENNReal.toReal_mono (measure_ne_top μ _) hn.le⟩
  have hS_bdd : BddBelow S := by
    have hi : (⋂ n : ℕ, {x | f x ≤ -(n : ℝ)}) = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      let ⟨n, _⟩ := exists_nat_gt (-f x)
      by linarith [show f x ≤ -(n : ℝ) from mem_iInter.mp hx n]
    have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ ↦ {x | f x ≤ -(n : ℝ)})
      (fun _ ↦ hnull_le _) (fun _ _ h _ (hx : f _ ≤ _) ↦ hx.trans (by gcongr)) ⟨0, by simp⟩
    rw [hi, measure_empty] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 2))).exists
    refine ⟨-(n : ℝ), fun t ht ↦ le_of_not_gt fun hlt ↦ ?_⟩
    have hltR : μ.real {x | f x ≤ -(n : ℝ)} < 1 / 2 := by
      rw [measureReal_def, show (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞).toReal by norm_num]
      exact ENNReal.toReal_strict_mono (by simp) hn
    have hmono : μ.real {x | f x ≤ t} ≤ μ.real {x | f x ≤ -(n : ℝ)} :=
      measureReal_mono fun _ (hx : f _ ≤ t) ↦ hx.trans hlt.le
    linarith [show 1 / 2 ≤ μ.real {x | f x ≤ t} from ht]
  let m : ℝ := sInf S
  have hinv : Antitone (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) :=
    fun _ _ hmn ↦ one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hm_le : 1 / 2 ≤ μ.real {x | f x ≤ m} := by
    choose t htS hta using fun n : ℕ ↦
      Real.lt_sInf_add_pos hS_ne (by positivity : (0 : ℝ) < 1 / (n + 1))
    have hIic : {x | f x ≤ m} = ⋂ n : ℕ, {x | f x ≤ m + 1 / (n + 1)} := by
      ext x; simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun hx n ↦ by linarith [show (0 : ℝ) < 1 / (n + 1) by positivity], fun hx ↦
        le_of_forall_pos_le_add fun δ hδ ↦
          let ⟨n, _⟩ := exists_nat_one_div_lt hδ; by linarith [hx n]⟩
    have hlim := tendsto_measure_iInter_atTop (μ := μ)
      (s := fun n : ℕ ↦ {x | f x ≤ m + 1 / (n + 1)}) (fun _ ↦ hnull_le _)
      (fun _ _ hmn _ (hx : f _ ≤ _) ↦ hx.trans (by linarith [hinv hmn])) ⟨0, by simp⟩
    rw [← hIic] at hlim
    refine ge_of_tendsto ((ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hlim)
      (Eventually.of_forall fun n ↦ (htS n).trans ?_)
    exact measureReal_mono fun _ (hx : f _ ≤ _) ↦ hx.trans (hta n).le
  have hm_ge : 1 / 2 ≤ μ.real {x | m ≤ f x} := by
    have hIio : {x | f x < m} = ⋃ n : ℕ, {x | f x ≤ m - 1 / (n + 1)} := by
      ext x; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun hx ↦ let ⟨n, _⟩ := exists_nat_one_div_lt (sub_pos.mpr hx); ⟨n, by linarith⟩,
        fun ⟨n, _⟩ ↦ by linarith [show (0 : ℝ) < 1 / (n + 1) by positivity]⟩
    have hlim := tendsto_measure_iUnion_atTop (μ := μ)
      (s := fun n : ℕ ↦ {x | f x ≤ m - 1 / (n + 1)})
      (fun _ _ hmn _ (hx : f _ ≤ _) ↦ hx.trans (by linarith [hinv hmn]))
    have hlt_le : μ.real {x | f x < m} ≤ 1 / 2 :=
      le_of_tendsto ((ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp
        (hIio ▸ hlim)) (Eventually.of_forall fun n ↦ le_of_not_gt fun hgt ↦
          by linarith [csInf_le hS_bdd hgt.le, show (0 : ℝ) < 1 / (n + 1) by positivity])
    rw [show {x | m ≤ f x} = {x | f x < m}ᶜ by ext x; simp [not_lt], probReal_compl_eq_one_sub₀
      ⟨{x | g x < m}, hf_int.aemeasurable.measurable_mk measurableSet_Iio,
        by filter_upwards [hf_int.aemeasurable.ae_eq_mk] with x hx; simp [g, hx]⟩]
    linarith
  have htail (t : ℝ) (ht : 0 ≤ t) :
      μ.real {x | t ≤ |f x - m|} ≤ 2 * C * Real.exp (-k * t ^ 2 / (L : ℝ) ^ 2) := by
    have hsub : {x | t ≤ |f x - m|} ⊆ {x | m + t ≤ f x} ∪ {x | f x ≤ m - t} := fun x hx ↦
      (le_abs.mp (mem_ofPred_eq.mp hx)).imp (fun h ↦ show m + t ≤ f x by linarith)
        (fun h ↦ show f x ≤ m - t by linarith)
    have hlo : μ.real {x | f x ≤ m - t} ≤ C * Real.exp (-k * t ^ 2 / (L : ℝ) ^ 2) :=
      (lipschitz_upper_tail hL_pos hf.neg hlevy ht (m := -m)
        (hm_ge.trans_eq (by congr 1; ext x; simp))).trans_eq' (by
          congr 1; ext x; simp only [mem_ofPred_eq, Pi.neg_apply]
          constructor <;> intro <;> linarith)
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (by linarith [lipschitz_upper_tail hL_pos hf hlevy ht hm_le]))
  let δ : ℝ := C * L * Real.sqrt (Real.pi / k)
  have hmean_dist : |∫ y, f y ∂μ - m| ≤ δ := by
    have hf_sub : Integrable (fun x ↦ |f x - m|) μ := by
      simpa [Real.norm_eq_abs] using (hf_int.sub (integrable_const m)).norm
    have hg_int : IntegrableOn (fun t : ℝ ↦ 2 * C * Real.exp (-(k / (L : ℝ) ^ 2) * t ^ 2))
        (Ioi 0) volume :=
      ((integrable_exp_neg_mul_sq (div_pos hk (sq_pos_of_pos hL_pos))).const_mul _).integrableOn
    have htail_int : IntegrableOn (fun t : ℝ ↦ μ.real {x | t ≤ |f x - m|}) (Ioi 0) volume :=
      hg_int.mono' (Antitone.measurable fun _ _ h ↦ measureReal_mono fun _ hx ↦
        h.trans hx).aestronglyMeasurable (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact (htail t ht.le).trans_eq (by congr 1; ring))
    have h1 : |∫ y, f y ∂μ - m| ≤ ∫ y, |f y - m| ∂μ := by
      conv_lhs => rw [← one_smul ℝ m, ← probReal_univ (μ := μ), ← integral_const m,
        ← integral_sub hf_int (integrable_const m)]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ f y - m)
    refine h1.trans (le_of_le_of_eq ((hf_sub.integral_eq_integral_meas_le
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)).trans_le
      (setIntegral_mono_on htail_int hg_int measurableSet_Ioi fun t ht ↦
        (htail t ht.le).trans_eq (by congr 1; ring))) ?_)
    rw [integral_const_mul, integral_gaussian_Ioi, div_div_eq_mul_div, mul_div_right_comm,
      Real.sqrt_mul (div_nonneg Real.pi_pos.le hk.le), Real.sqrt_sq hL_pos.le]
    dsimp only [δ]; ring
  by_cases hε_small : ε ≤ 2 * δ
  · have hδ_sq : δ ^ 2 = C ^ 2 * (L : ℝ) ^ 2 * (Real.pi / k) := by
      dsimp only [δ]; rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg Real.pi_pos.le hk.le)]
    have hexp_le : k * ε ^ 2 / (4 * (L : ℝ) ^ 2) ≤ C ^ 2 * Real.pi :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hε hε_small 2) hk.le) (by positivity)).trans_eq
        (by rw [show (2 * δ) ^ 2 = 4 * δ ^ 2 by ring, hδ_sq]; field_simp)
    have h1_le : 1 ≤ Real.exp (C ^ 2 * Real.pi) * Real.exp (-k * ε ^ 2 / (4 * (L : ℝ) ^ 2)) := by
      rw [← Real.exp_add, neg_mul, neg_div]; exact Real.one_le_exp (by linarith)
    exact measureReal_le_one.trans
      (by linarith [show 0 ≤ 2 * C * Real.exp (-k * ε ^ 2 / (4 * (L : ℝ) ^ 2)) by positivity])
  · have hsub : {x | ε ≤ |f x - ∫ y, f y ∂μ|} ⊆ {x | ε / 2 ≤ |f x - m|} := fun x hx ↦ by
      have := abs_sub_le (f x) m (∫ y, f y ∂μ); rw [abs_sub_comm m (∫ y, f y ∂μ)] at this
      exact mem_ofPred_eq.mpr (by linarith [mem_ofPred_eq.mp hx, not_le.mp hε_small])
    refine (measureReal_mono hsub).trans ((htail (ε / 2) (by linarith)).trans ?_)
    rw [show -k * (ε / 2) ^ 2 / (L : ℝ) ^ 2 = -k * ε ^ 2 / (4 * (L : ℝ) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (C ^ 2 * Real.pi)])
      (Real.exp_pos _).le

/-- Product space $X \times Y$ endowed with the $\ell_1$ sum metric
$d((x_1, y_1), (x_2, y_2)) = d_X(x_1, x_2) + d_Y(y_1, y_2)$ for Milman's product theorem. -/
@[ext]
structure SumMetricProd (X Y : Type*) where
  /-- First coordinate. -/
  fst : X
  /-- Second coordinate. -/
  snd : Y

/-- Canonical projection from `SumMetricProd X Y` to `X × Y`. -/
@[expose, nolint defsWithUnderscore]
def SumMetricProd.toProd {X Y : Type*} (p : SumMetricProd X Y) : X × Y := (p.fst, p.snd)

/-- Canonical injection from `X × Y` to `SumMetricProd X Y`. -/
@[expose, nolint defsWithUnderscore]
def SumMetricProd.ofProd {X Y : Type*} (p : X × Y) : SumMetricProd X Y := ⟨p.1, p.2⟩

/-- Evaluation of `SumMetricProd.toProd` on `SumMetricProd.ofProd`. -/
@[simp, grind =] lemma SumMetricProd.toProd_ofProd {X Y : Type*} (p : X × Y) :
    SumMetricProd.toProd (SumMetricProd.ofProd p) = p := rfl

/-- Evaluation of `SumMetricProd.ofProd` on `SumMetricProd.toProd`. -/
@[simp, grind =] lemma SumMetricProd.ofProd_toProd {X Y : Type*} (p : SumMetricProd X Y) :
    SumMetricProd.ofProd (SumMetricProd.toProd p) = p := rfl

/-- First coordinate of `SumMetricProd.ofProd`. -/
@[simp, grind =] lemma SumMetricProd.fst_ofProd {X Y : Type*} (p : X × Y) :
    (SumMetricProd.ofProd p).fst = p.1 := rfl

/-- Second coordinate of `SumMetricProd.ofProd`. -/
@[simp, grind =] lemma SumMetricProd.snd_ofProd {X Y : Type*} (p : X × Y) :
    (SumMetricProd.ofProd p).snd = p.2 := rfl

/-- Pseudo-metric space instance on `SumMetricProd X Y` with
`dist p q = dist p.fst q.fst + dist p.snd q.snd`. -/
noncomputable instance instPseudoMetricSpaceSumMetricProd {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] : PseudoMetricSpace (SumMetricProd X Y) where
  dist p q := dist p.fst q.fst + dist p.snd q.snd
  dist_self p := by simp
  dist_comm p q := by simp [dist_comm]
  dist_triangle p q r :=
    (add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _)).trans_eq (add_add_add_comm _ _ _ _)

/-- Metric space instance on `SumMetricProd X Y` with
`dist p q = dist p.fst q.fst + dist p.snd q.snd`. -/
noncomputable instance instMetricSpaceSumMetricProd {X Y : Type*} [MetricSpace X] [MetricSpace Y] :
    MetricSpace (SumMetricProd X Y) where
  eq_of_dist_eq_zero {p q} h := by
    change dist p.fst q.fst + dist p.snd q.snd = 0 at h
    have h1 : 0 ≤ dist p.fst q.fst := dist_nonneg; have h2 : 0 ≤ dist p.snd q.snd := dist_nonneg
    exact SumMetricProd.ext (eq_of_dist_eq_zero (by linarith)) (eq_of_dist_eq_zero (by linarith))

/-- Evaluation of distance on `SumMetricProd X Y`. -/
@[simp, grind =] lemma SumMetricProd.dist_eq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (p q : SumMetricProd X Y) :
    dist p q = dist p.fst q.fst + dist p.snd q.snd := by rfl

/-- Measurable space instance on `SumMetricProd X Y` pulled back from `X × Y`. -/
instance instMeasurableSpaceSumMetricProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] :
    MeasurableSpace (SumMetricProd X Y) :=
  MeasurableSpace.comap SumMetricProd.toProd inferInstance

/-- Homeomorphism identifying `SumMetricProd X Y` with `X × Y`. -/
def SumMetricProd.homeomorphProd (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    SumMetricProd X Y ≃ₜ X × Y where
  toFun := SumMetricProd.toProd; invFun := SumMetricProd.ofProd
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := Metric.continuous_iff.mpr fun p ε hε ↦ ⟨ε, hε, fun q hq ↦
    show max (dist q.fst p.fst) (dist q.snd p.snd) < ε from max_lt
      (by linarith [dist_nonneg (x := q.snd) (y := p.snd), SumMetricProd.dist_eq q p, hq])
      (by linarith [dist_nonneg (x := q.fst) (y := p.fst), SumMetricProd.dist_eq q p, hq])⟩
  continuous_invFun := Metric.continuous_iff.mpr fun p ε hε ↦ ⟨ε / 2, half_pos hε, fun q hq ↦ by
    have h := max_lt_iff.mp (show max (dist q.1 p.1) (dist q.2 p.2) < ε / 2 from hq)
    simp only [SumMetricProd.dist_eq, SumMetricProd.fst_ofProd, SumMetricProd.snd_ofProd]
    linarith [h.1, h.2]⟩

/-- Second-countable topology on `SumMetricProd X Y`. -/
instance instSecondCountableTopologySumMetricProd {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] :
    SecondCountableTopology (SumMetricProd X Y) :=
  (SumMetricProd.homeomorphProd X Y).isEmbedding.secondCountableTopology

/-- Measurable equivalence identifying `SumMetricProd X Y` with `X × Y`. -/
def SumMetricProd.measurableEquivProd (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :
    SumMetricProd X Y ≃ᵐ X × Y where
  toFun := SumMetricProd.toProd; invFun := SumMetricProd.ofProd
  left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun := measurable_iff_comap_le.mpr le_rfl
  measurable_invFun := fun _ ⟨_, ht, h⟩ ↦ h ▸ ht

/-- Borel space instance on `SumMetricProd X Y` under second-countability of one factor. -/
instance instBorelSpaceSumMetricProd {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopologyEither X Y] :
    BorelSpace (SumMetricProd X Y) :=
  (SumMetricProd.measurableEquivProd X Y).measurableEmbedding.borelSpace
    (SumMetricProd.homeomorphProd X Y).isInducing

/-- Product probability measure on `SumMetricProd X Y`. -/
noncomputable def SumMetricProd.prodMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) : Measure (SumMetricProd X Y) :=
  (μ.prod ν).map SumMetricProd.ofProd

attribute [nolint defsWithUnderscore] SumMetricProd.fst SumMetricProd.snd
  instPseudoMetricSpaceSumMetricProd instMetricSpaceSumMetricProd
  instMeasurableSpaceSumMetricProd SumMetricProd.homeomorphProd
  SumMetricProd.measurableEquivProd SumMetricProd.prodMeasure

/-- Definitional unfolding of `SumMetricProd.prodMeasure`. -/
theorem SumMetricProd.prodMeasure_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) :
    SumMetricProd.prodMeasure μ ν = (μ.prod ν).map SumMetricProd.ofProd := by rfl

/-- The product of two probability measures on `SumMetricProd X Y` is a probability measure. -/
instance instIsProbabilityMeasureSumMetricProd {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (SumMetricProd.prodMeasure μ ν) :=
  SumMetricProd.prodMeasure_def μ ν ▸ inferInstance

private lemma thickening_closure_eq {X : Type*} [PseudoMetricSpace X] (r : ℝ) (A : Set X) :
    Metric.thickening r (closure A) = Metric.thickening r A := by
  refine le_antisymm ?_ (Metric.thickening_subset_of_subset r subset_closure)
  intro x hx; obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨a, ha, hya⟩ := Metric.mem_closure_iff.mp hy (r - dist x y) (sub_pos.mpr hxy)
  exact Metric.mem_thickening_iff.mpr ⟨a, ha, (dist_triangle x y a).trans_lt (by linarith)⟩

private lemma sumMetricProd_real_eq_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν]
    {T : Set (SumMetricProd X Y)} (hT : MeasurableSet T) :
    (SumMetricProd.prodMeasure μ ν).real T =
      ∫ x : X, ν.real {y | SumMetricProd.ofProd (x, y) ∈ T} ∂μ := by
  have hof : Measurable (SumMetricProd.ofProd : X × Y → SumMetricProd X Y) :=
    (SumMetricProd.measurableEquivProd X Y).symm.measurable
  have hS : MeasurableSet (SumMetricProd.ofProd ⁻¹' T) := hof hT
  rw [SumMetricProd.prodMeasure_def, measureReal_def, Measure.map_apply hof hT,
    Measure.prod_apply hS, ← integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ measure_lt_top ν _)]; rfl

/-- **Milman's product theorem** (`Example 3.2` in Milman–Schechtman 1988) on `SumMetricProd X Y`:
if $\mu$ and $\nu$ satisfy Lévy thickening bounds with weights $w_1, w_2 \ge 0$, then
`(SumMetricProd.prodMeasure μ ν).real (Metric.thickening r A)ᶜ ≤
(3 * C₁ + 4 * C₂) * exp(-(min c₁ c₂ / 36) * min w₁ w₂ * r^2)` for all $r \ge 0$ and
$A$ with $\mu \otimes \nu(A) \ge 1/2$. -/
theorem prodMeasure_sumMetricProd_thickening_compl_le {X Y : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopologyEither X Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C₁ c₁ w₁ C₂ c₂ w₂ : ℝ} (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hw₁ : 0 ≤ w₁)
    (hC₂ : 0 < C₂) (hc₂ : 0 < c₂) (hw₂ : 0 ≤ w₂)
    (hμ : ∀ r ≥ 0, ∀ B : Set X, 1 / 2 ≤ μ.real B →
      μ.real (Metric.thickening r B)ᶜ ≤ C₁ * Real.exp (-c₁ * w₁ * r ^ 2))
    (hν : ∀ r ≥ 0, ∀ D : Set Y, 1 / 2 ≤ ν.real D →
      ν.real (Metric.thickening r D)ᶜ ≤ C₂ * Real.exp (-c₂ * w₂ * r ^ 2))
    {r : ℝ} (hr : 0 ≤ r) {A : Set (SumMetricProd X Y)}
    (hA : 1 / 2 ≤ (SumMetricProd.prodMeasure μ ν).real A) :
    (SumMetricProd.prodMeasure μ ν).real (Metric.thickening r A)ᶜ ≤
      (3 * C₁ + 4 * C₂) * Real.exp (-(min c₁ c₂ / 36) * min w₁ w₂ * r ^ 2) := by
  have hexp₁ : Real.exp (-c₁ * w₁ * (r / 6) ^ 2) ≤
      Real.exp (-(min c₁ c₂ / 36) * min w₁ w₂ * r ^ 2) := Real.exp_le_exp.mpr (by
    have h := mul_le_mul (min_le_left c₁ c₂) (min_le_left w₁ w₂) (le_min hw₁ hw₂) hc₁.le
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg r)])
  have hexp₂ : Real.exp (-c₂ * w₂ * (r / 6) ^ 2) ≤
      Real.exp (-(min c₁ c₂ / 36) * min w₁ w₂ * r ^ 2) := Real.exp_le_exp.mpr (by
    have h := mul_le_mul (min_le_right c₁ c₂) (min_le_right w₁ w₂) (le_min hw₁ hw₂) hc₂.le
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg r)])
  let A' : Set (SumMetricProd X Y) := closure A
  have hA'_mass := hA.trans (measureReal_mono (s₁ := A) subset_closure)
  rw [← thickening_closure_eq r A]
  let slice : X → Set Y := fun x ↦ {y | SumMetricProd.ofProd (x, y) ∈ A'}
  have hS_meas : MeasurableSet (SumMetricProd.ofProd ⁻¹' A') :=
    (SumMetricProd.measurableEquivProd X Y).symm.measurable isClosed_closure.measurableSet
  have hmass_S := sumMetricProd_real_eq_integral μ ν (T := A') isClosed_closure.measurableSet
  let B : Set X := {x | 1 / 4 ≤ ν.real (slice x)}
  have hB_meas : MeasurableSet B :=
    measurableSet_le measurable_const (measurable_measure_prodMk_left hS_meas).ennreal_toReal
  have hB_mass : 1 / 3 ≤ μ.real B := by
    let g : X → ℝ := fun x ↦ (1 / 4 : ℝ) + B.indicator (fun _ ↦ (3 / 4 : ℝ)) x
    have hle_g (x : X) : ν.real (slice x) ≤ g x := by
      dsimp only [g]; by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]; linarith [measureReal_le_one (μ := ν) (s := slice x)]
      · rw [indicator_of_notMem hx, add_zero]; exact (not_le.mp hx).le
    have hint_g : ∫ x : X, g x ∂μ = 1 / 4 + (3 / 4) * μ.real B := by
      rw [integral_add (integrable_const _) (Integrable.indicator (integrable_const _) hB_meas),
        integral_const, probReal_univ, one_smul, integral_indicator hB_meas, setIntegral_const,
        smul_eq_mul]; ring
    linarith [hA'_mass.trans (hmass_S ▸ (integral_mono
      (Measure.integrable_measure_prodMk_left hS_meas (measure_ne_top (μ.prod ν) _))
      ((integrable_const _).add (Integrable.indicator (integrable_const _) hB_meas))
      hle_g).trans_eq hint_g)]
  by_cases hB1 : μ.real (Metric.thickening (r / 3) B) < 1 / 2
  · have hB1c : 1 / 2 ≤ μ.real (Metric.thickening (r / 3) B)ᶜ := by
      rw [probReal_compl_eq_one_sub Metric.isOpen_thickening.measurableSet]; linarith
    have h13 := hB_mass.trans ((measureReal_mono (subset_thickening_compl_compl (r / 3) B)).trans
      (hμ (r / 3) (by linarith) _ hB1c))
    have hexp₁' : Real.exp (-c₁ * w₁ * (r / 3) ^ 2) ≤ _ :=
      (Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ c₁ * w₁ * r ^ 2 by positivity])).trans hexp₁
    exact measureReal_le_one.trans <| by
      linarith [mul_le_mul_of_nonneg_left hexp₁' hC₁.le,
        show 0 ≤ 4 * C₂ * Real.exp (-(min c₁ c₂ / 36) * min w₁ w₂ * r ^ 2) by positivity]
  · have hB1 : 1 / 2 ≤ μ.real (Metric.thickening (r / 3) B) := not_lt.mp hB1
    by_cases hy_small : ∃ x ∈ B, ν.real (Metric.thickening (r / 3) (slice x)) < 1 / 2
    · obtain ⟨x, hxB, hx_lt⟩ := hy_small
      have hDx : 1 / 2 ≤ ν.real (Metric.thickening (r / 3) (slice x))ᶜ := by
        rw [probReal_compl_eq_one_sub Metric.isOpen_thickening.measurableSet]; linarith
      have h14 := (show 1 / 4 ≤ ν.real (slice x) from hxB).trans
        ((measureReal_mono (subset_thickening_compl_compl (r / 3) (slice x))).trans
          (hν (r / 3) (by linarith) _ hDx))
      have hexp₂' : Real.exp (-c₂ * w₂ * (r / 3) ^ 2) ≤ _ :=
        (Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ c₂ * w₂ * r ^ 2 by positivity])).trans hexp₂
      exact measureReal_le_one.trans <| by
        linarith [mul_le_mul_of_nonneg_left hexp₂' hC₂.le,
          show 0 ≤ 3 * C₁ * Real.exp (-(min c₁ c₂ / 36) * min w₁ w₂ * r ^ 2) by positivity]
    · push Not at hy_small
      let U : Set X := Metric.thickening (r / 6) (Metric.thickening (r / 3) B)
      have hU_m : MeasurableSet U := Metric.isOpen_thickening.measurableSet
      have hW_bd (x : X) (hxU : x ∈ U) :
          ν.real {y | SumMetricProd.ofProd (x, y) ∈ (Metric.thickening r A')ᶜ} ≤
            C₂ * Real.exp (-c₂ * w₂ * (r / 6) ^ 2) := by
        obtain ⟨x₀, hx₀B, hxx₀⟩ :=
          Metric.mem_thickening_iff.mp (thickening_thickening_subset_local B hxU)
        have hsub_W : {y | SumMetricProd.ofProd (x, y) ∈ (Metric.thickening r A')ᶜ} ⊆
            (Metric.thickening (r / 6) (Metric.thickening (r / 3) (slice x₀)))ᶜ := by
          intro y hyW hy_t
          obtain ⟨y₀, hy₀, hyy₀⟩ :=
            Metric.mem_thickening_iff.mp (thickening_thickening_subset_local (slice x₀) hy_t)
          refine hyW (Metric.mem_thickening_iff.mpr ⟨SumMetricProd.ofProd (x₀, y₀), hy₀, ?_⟩)
          simp only [SumMetricProd.dist_eq, SumMetricProd.fst_ofProd, SumMetricProd.snd_ofProd]
          linarith
        exact (measureReal_mono hsub_W).trans (hν (r / 6) (by linarith) _ (hy_small x₀ hx₀B))
      let M₂ : ℝ := C₂ * Real.exp (-c₂ * w₂ * (r / 6) ^ 2)
      let bound : X → ℝ := fun x ↦ U.indicator (fun _ ↦ M₂) x + Uᶜ.indicator (fun _ ↦ (1 : ℝ)) x
      have hle_b (x : X) :
          ν.real {y | SumMetricProd.ofProd (x, y) ∈ (Metric.thickening r A')ᶜ} ≤ bound x := by
        dsimp only [bound]; by_cases hx : x ∈ U
        · rw [indicator_of_mem hx, indicator_of_notMem (notMem_compl_iff.mpr hx), add_zero]
          exact hW_bd x hx
        · rw [indicator_of_notMem hx, indicator_of_mem hx, zero_add]; exact measureReal_le_one
      have hI₁ : Integrable (U.indicator fun _ ↦ M₂) μ := (integrable_const _).indicator hU_m
      have hI₂ : Integrable (Uᶜ.indicator fun _ ↦ (1 : ℝ)) μ :=
        (integrable_const _).indicator hU_m.compl
      have hsum_le := calc
        (SumMetricProd.prodMeasure μ ν).real (Metric.thickening r A')ᶜ
          = ∫ x : X, ν.real {y | SumMetricProd.ofProd (x, y) ∈ (Metric.thickening r A')ᶜ} ∂μ :=
            sumMetricProd_real_eq_integral μ ν Metric.isOpen_thickening.measurableSet.compl
        _ ≤ ∫ x : X, bound x ∂μ := integral_mono (Measure.integrable_measure_prodMk_left
            ((SumMetricProd.measurableEquivProd X Y).symm.measurable
              Metric.isOpen_thickening.measurableSet.compl) (measure_ne_top (μ.prod ν) _))
            (hI₁.add hI₂) hle_b
        _ = μ.real U * M₂ + μ.real Uᶜ := by
            rw [integral_add hI₁ hI₂, integral_indicator hU_m, integral_indicator hU_m.compl,
              setIntegral_const, setIntegral_const]; simp [smul_eq_mul]
        _ ≤ M₂ + C₁ * Real.exp (-c₁ * w₁ * (r / 6) ^ 2) := by
            linarith [mul_le_mul_of_nonneg_right (measureReal_le_one (μ := μ) (s := U))
              (by positivity : 0 ≤ M₂), hμ (r / 6) (by linarith) _ hB1]
      nlinarith [mul_le_mul_of_nonneg_left hexp₁ hC₁.le, mul_le_mul_of_nonneg_left hexp₂ hC₂.le,
        Real.exp_pos (-(min c₁ c₂ / 36) * min w₁ w₂ * r ^ 2)]

/-- Lévy concentration function bound for Milman's product theorem on `SumMetricProd X Y`. -/
theorem levyConcentrationFunc_sumMetricProd_le {X Y : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopologyEither X Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C₁ c₁ w₁ C₂ c₂ w₂ : ℝ} (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hw₁ : 0 ≤ w₁)
    (hC₂ : 0 < C₂) (hc₂ : 0 < c₂) (hw₂ : 0 ≤ w₂)
    (hμ : ∀ r ≥ 0, levyConcentrationFunc μ r ≤ C₁ * Real.exp (-c₁ * w₁ * r ^ 2))
    (hν : ∀ r ≥ 0, levyConcentrationFunc ν r ≤ C₂ * Real.exp (-c₂ * w₂ * r ^ 2))
    {r : ℝ} (hr : 0 ≤ r) :
    levyConcentrationFunc (SumMetricProd.prodMeasure μ ν) r ≤
      (3 * C₁ + 4 * C₂) * Real.exp (-(min c₁ c₂ / 36) * min w₁ w₂ * r ^ 2) := by
  refine levyConcentrationFunc_le_of_forall _ _ _ fun A hA ↦ ?_
  rw [← probReal_compl_eq_one_sub Metric.isOpen_thickening.measurableSet]
  exact prodMeasure_sumMetricProd_thickening_compl_le hC₁ hc₁ hw₁ hC₂ hc₂ hw₂
    (fun s hs B hB ↦ (measureReal_thickening_compl_le_levyConcentrationFunc μ s hB).trans (hμ s hs))
    (fun s hs D hD ↦ (measureReal_thickening_compl_le_levyConcentrationFunc ν s hD).trans (hν s hs))
    hr hA

/-- Product of two weighted normal Lévy families on `SumMetricProd` is a weighted normal Lévy
family with weight `min (w₁ n) (w₂ n)`. -/
theorem isNormalLevyFamilyWith_sumMetricProd_min {w₁ w₂ : ℕ → ℝ} {X Y : ℕ → Type*}
    [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    [∀ n, MetricSpace (Y n)] [∀ n, MeasurableSpace (Y n)] [∀ n, BorelSpace (Y n)]
    [∀ n, SecondCountableTopologyEither (X n) (Y n)]
    {μ : ∀ n, Measure (X n)} {ν : ∀ n, Measure (Y n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    (hw₁ : ∀ n, 0 ≤ w₁ n) (hw₂ : ∀ n, 0 ≤ w₂ n)
    (hμ : IsNormalLevyFamilyWith w₁ μ) (hν : IsNormalLevyFamilyWith w₂ ν) :
    IsNormalLevyFamilyWith (fun n ↦ min (w₁ n) (w₂ n))
      (fun n ↦ SumMetricProd.prodMeasure (μ n) (ν n)) := by
  rcases hμ with ⟨C₁, c₁, hC₁, hc₁, hbd₁⟩; rcases hν with ⟨C₂, c₂, hC₂, hc₂, hbd₂⟩
  exact ⟨3 * C₁ + 4 * C₂, min c₁ c₂ / 36, by positivity, by positivity, fun n r hr ↦
    levyConcentrationFunc_sumMetricProd_le hC₁ hc₁ (hw₁ n) hC₂ hc₂ (hw₂ n) (hbd₁ n) (hbd₂ n) hr⟩

/-- Product of two classical normal Lévy families on `SumMetricProd` is a normal Lévy family. -/
theorem isNormalLevyFamily_sumMetricProd {X Y : ℕ → Type*}
    [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    [∀ n, MetricSpace (Y n)] [∀ n, MeasurableSpace (Y n)] [∀ n, BorelSpace (Y n)]
    [∀ n, SecondCountableTopologyEither (X n) (Y n)]
    {μ : ∀ n, Measure (X n)} {ν : ∀ n, Measure (Y n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    (hμ : IsNormalLevyFamily μ) (hν : IsNormalLevyFamily ν) :
    IsNormalLevyFamily (fun n ↦ SumMetricProd.prodMeasure (μ n) (ν n)) := by
  simpa only [IsNormalLevyFamily, min_self] using
    isNormalLevyFamilyWith_sumMetricProd_min (fun n ↦ Nat.cast_nonneg n)
      (fun n ↦ Nat.cast_nonneg n) hμ hν

/-- Product of two classical normal Lévy families on `SumMetricProd` is a
`MeasureTheory.IsLevyFamily`. -/
theorem isLevyFamily_sumMetricProd {X Y : ℕ → Type*}
    [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    [∀ n, MetricSpace (Y n)] [∀ n, MeasurableSpace (Y n)] [∀ n, BorelSpace (Y n)]
    [∀ n, SecondCountableTopologyEither (X n) (Y n)]
    {μ : ∀ n, Measure (X n)} {ν : ∀ n, Measure (Y n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    (hμ : IsNormalLevyFamily μ) (hν : IsNormalLevyFamily ν) :
    MeasureTheory.IsLevyFamily (fun n ↦ SumMetricProd.prodMeasure (μ n) (ν n)) :=
  isLevyFamily_of_isNormalLevyFamily (isNormalLevyFamily_sumMetricProd hμ hν)

/-- Product of two weighted normal Lévy families on the standard `Prod` space (`max` metric)
is a weighted normal Lévy family with weight `min (w₁ n) (w₂ n)`. -/
theorem isNormalLevyFamilyWith_prod_min {w₁ w₂ : ℕ → ℝ} {X Y : ℕ → Type*}
    [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    [∀ n, MetricSpace (Y n)] [∀ n, MeasurableSpace (Y n)] [∀ n, BorelSpace (Y n)]
    [∀ n, SecondCountableTopologyEither (X n) (Y n)]
    {μ : ∀ n, Measure (X n)} {ν : ∀ n, Measure (Y n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    (hw₁ : ∀ n, 0 ≤ w₁ n) (hw₂ : ∀ n, 0 ≤ w₂ n)
    (hμ : IsNormalLevyFamilyWith w₁ μ) (hν : IsNormalLevyFamilyWith w₂ ν) :
    IsNormalLevyFamilyWith (fun n ↦ min (w₁ n) (w₂ n)) (fun n ↦ (μ n).prod (ν n)) := by
  obtain ⟨C, c, hC, hc, hbd⟩ := isNormalLevyFamilyWith_sumMetricProd_min hw₁ hw₂ hμ hν
  refine ⟨C, c, hC, hc, fun n r hr ↦ (levyConcentrationFunc_le_of_forall _ _ _ fun S hS ↦ ?_).trans
    (hbd n r hr)⟩
  let hemb : MeasurableEmbedding (SumMetricProd.ofProd : X n × Y n → SumMetricProd (X n) (Y n)) :=
    (SumMetricProd.measurableEquivProd (X n) (Y n)).symm.measurableEmbedding
  let A : Set (SumMetricProd (X n) (Y n)) := SumMetricProd.ofProd '' S
  have hA_mass : 1 / 2 ≤ (SumMetricProd.prodMeasure (μ n) (ν n)).real A := hS.trans_eq (by
    rw [SumMetricProd.prodMeasure_def, measureReal_def, measureReal_def, hemb.map_apply,
      hemb.injective.preimage_image])
  have hthick_sub : SumMetricProd.ofProd ⁻¹' Metric.thickening r A ⊆ Metric.thickening r S := by
    intro p hp; obtain ⟨_, ⟨q, hqS, rfl⟩, hpq⟩ := Metric.mem_thickening_iff.mp hp
    refine Metric.mem_thickening_iff.mpr ⟨q, hqS, ?_⟩
    simp only [SumMetricProd.dist_eq, SumMetricProd.fst_ofProd, SumMetricProd.snd_ofProd] at hpq
    exact max_lt (by linarith [dist_nonneg (x := p.2) (y := q.2)])
      (by linarith [dist_nonneg (x := p.1) (y := q.1)])
  have hreal_le : ((μ n).prod (ν n)).real (Metric.thickening r S)ᶜ ≤
      (SumMetricProd.prodMeasure (μ n) (ν n)).real (Metric.thickening r A)ᶜ := by
    rw [SumMetricProd.prodMeasure_def, measureReal_def, measureReal_def,
      Measure.map_apply hemb.measurable Metric.isOpen_thickening.measurableSet.compl]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun p hp hpA ↦ hp (hthick_sub hpA))
  rw [← probReal_compl_eq_one_sub Metric.isOpen_thickening.measurableSet]
  exact hreal_le.trans (measureReal_thickening_compl_le_levyConcentrationFunc _ r hA_mass)

/-! ### Part 3: Schmidt-Orbit Lipschitz Bounds and Exponential Typicality on Separable Orbits -/

private noncomputable def euclideanSpaceCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β where
  toFun x := WithLp.toLp 2 (x.ofLp ∘ e.symm)
  invFun y := WithLp.toLp 2 (y.ofLp ∘ e)
  left_inv _ := (by ext; simp); right_inv _ := (by ext; simp)
  map_add' _ _ := (by ext; simp); map_smul' _ _ := (by ext; simp)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    exact e.symm.sum_comp fun i ↦ ‖x.ofLp i‖ ^ 2

private lemma nuclear_reindex_qubitSplit_symm {nA nB : ℕ}
    (M : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ (EuclideanSpace ℂ (QubitIdx (nA + nB)))
        (EuclideanSpace ℂ (QubitIdx (nA + nB))) (Matrix.toEuclideanLin
          (Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm M)) =
      TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ (EuclideanSpace ℂ (QubitIdx nA × QubitIdx nB))
        (EuclideanSpace ℂ (QubitIdx nA × QubitIdx nB)) (Matrix.toEuclideanLin M) := by
  let E := euclideanSpaceCongr (qubitSplitEquiv nA nB).symm
  have hlin : Matrix.toEuclideanLin (Matrix.reindex (qubitSplitEquiv nA nB).symm
      (qubitSplitEquiv nA nB).symm M) =
      (E : _ →ₗ[ℂ] _) ∘ₗ Matrix.toEuclideanLin M ∘ₗ (E.symm : _ →ₗ[ℂ] _) := by
    ext1 y; apply PiLp.ext; intro i
    change ((Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm M) *ᵥ
      y.ofLp) i = (M *ᵥ (y.ofLp ∘ (qubitSplitEquiv nA nB).symm)) (qubitSplitEquiv nA nB i)
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm]
    simpa [Function.comp_apply] using Equiv.sum_comp (qubitSplitEquiv nA nB) fun p ↦
      M (qubitSplitEquiv nA nB i) p * (y.ofLp ∘ (qubitSplitEquiv nA nB).symm) p
  simp only [hlin, TauCeti.UnitarilyInvariantSeminorm.nuclear_apply,
    LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

private lemma reindex_sub_local {m n : Type*} (e : m ≃ n) (A B : Matrix m m ℂ) :
    Matrix.reindex e e A - Matrix.reindex e e B = Matrix.reindex e e (A - B) := by ext i j; simp

private lemma isPureStateMatrix_reindex_of_mem_schmidtOrbit {nA nB : ℕ}
    {ρ₀ ψ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ}
    (hρ₀ : IsPureStateMatrix ρ₀) (hψ : ψ ∈ schmidtOrbit ρ₀) :
    IsPureStateMatrix (Matrix.reindex (qubitSplitEquiv nA nB).symm
      (qubitSplitEquiv nA nB).symm ψ) := by
  rcases (mem_schmidtOrbit_iff _ _).mp hψ with ⟨UA, UB, rfl⟩
  exact isPureStateMatrix_reindex_qubitSplit_symm (isPureStateMatrix_bipartiteUnitaryConj UA UB hρ₀)

/-- **Eq. (676) trace-norm Lipschitz bound on Schmidt orbits** (Section 4.1, line 676):
for any states $\psi, \varphi \in \mathscr{S}_\lambda$,
$d\,|\mathrm{Re}\,\mathrm{Tr}[Q(\psi^{\otimes 4} - \varphi^{\otimes 4})]| \le
\frac{27}{5}\|\psi - \varphi\|_1$. -/
theorem abs_two_pow_mul_trace_pauliQ_schmidtOrbit_sub_le {nA nB : ℕ}
    (ι : QubitIdx nA ↪ QubitIdx nB) {lam : QubitIdx nA → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    {ψ φ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ}
    (hψ : ψ ∈ schmidtOrbit (schmidtRefState ι lam))
    (hφ : φ ∈ schmidtOrbit (schmidtRefState ι lam)) :
    let ψ' := Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm ψ
    let φ' := Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm φ
    (2 : ℝ) ^ (nA + nB) * |((pauliQ (nA + nB) * (ψ'.kroneckerPower (Fin 4) -
        φ'.kroneckerPower (Fin 4))).trace.re)| ≤
      (27 / 5 : ℝ) * TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ
        (EuclideanSpace ℂ (QubitIdx nA × QubitIdx nB))
        (EuclideanSpace ℂ (QubitIdx nA × QubitIdx nB)) (Matrix.toEuclideanLin (ψ - φ)) := by
  dsimp only; have hρ := isPureStateMatrix_schmidtRefState ι hnonneg hsum
  simpa only [reindex_sub_local, nuclear_reindex_qubitSplit_symm] using
    abs_two_pow_mul_trace_pauliQ_sub_le (isPureStateMatrix_reindex_of_mem_schmidtOrbit hρ hψ)
      (isPureStateMatrix_reindex_of_mem_schmidtOrbit hρ hφ)

/-- **Trace-norm Lipschitz bound for `bipartiteStabilizerEntropy` on Schmidt orbits**:
$|M_{\mathrm{lin}}(\psi) - M_{\mathrm{lin}}(\varphi)| \le \frac{27}{5}\|\psi - \varphi\|_1$
for all $\psi, \varphi \in \mathscr{S}_\lambda$. -/
theorem abs_linearSE_schmidtOrbit_sub_le {nA nB : ℕ}
    (ι : QubitIdx nA ↪ QubitIdx nB) {lam : QubitIdx nA → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    {ψ φ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ}
    (hψ : ψ ∈ schmidtOrbit (schmidtRefState ι lam))
    (hφ : φ ∈ schmidtOrbit (schmidtRefState ι lam)) :
    |bipartiteStabilizerEntropy nA nB ψ - bipartiteStabilizerEntropy nA nB φ| ≤
      (27 / 5 : ℝ) * TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ
        (EuclideanSpace ℂ (QubitIdx nA × QubitIdx nB))
        (EuclideanSpace ℂ (QubitIdx nA × QubitIdx nB)) (Matrix.toEuclideanLin (ψ - φ)) := by
  rw [bipartiteStabilizerEntropy_def, bipartiteStabilizerEntropy_def]
  have hρ := isPureStateMatrix_schmidtRefState ι hnonneg hsum
  simpa only [reindex_sub_local, nuclear_reindex_qubitSplit_symm] using
    abs_linearStabilizerEntropy_sub_le (isPureStateMatrix_reindex_of_mem_schmidtOrbit hρ hψ)
      (isPureStateMatrix_reindex_of_mem_schmidtOrbit hρ hφ)

/-- **Product-sphere Lipschitz bound for `bipartiteStabilizerEntropy` on separable states**:
$|M_{\mathrm{lin}}(|u_1\rangle\langle u_1| \otimes |v_1\rangle\langle v_1|) -
M_{\mathrm{lin}}(|u_2\rangle\langle u_2| \otimes |v_2\rangle\langle v_2|)| \le
4\sqrt{2}\,(\|u_1 - u_2\| + \|v_1 - v_2\|)$ for unit vectors $u_1, u_2, v_1, v_2$. -/
theorem abs_linearSE_bipartiteTensor_pureStateDensity_sub_le {nA nB : ℕ}
    {u₁ u₂ : EuclideanSpace ℂ (QubitIdx nA)} {v₁ v₂ : EuclideanSpace ℂ (QubitIdx nB)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    |bipartiteStabilizerEntropy nA nB (Matrix.pureStateDensity u₁ ⊗ₖ Matrix.pureStateDensity v₁) -
        bipartiteStabilizerEntropy nA nB
          (Matrix.pureStateDensity u₂ ⊗ₖ Matrix.pureStateDensity v₂)| ≤
      4 * Real.sqrt 2 * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := by
  let ρA₁ := Matrix.pureStateDensity u₁; let ρA₂ := Matrix.pureStateDensity u₂
  let ρB₁ := Matrix.pureStateDensity v₁; let ρB₂ := Matrix.pureStateDensity v₂
  have hA₁ := isPureStateMatrix_pureStateDensity hu₁
  have hA₂ := isPureStateMatrix_pureStateDensity hu₂
  have hB₁ := isPureStateMatrix_pureStateDensity hv₁
  have hB₂ := isPureStateMatrix_pureStateDensity hv₂
  rw [bipartiteStabilizerEntropy_def, bipartiteStabilizerEntropy_def, ← bipartiteTensor_def,
    ← bipartiteTensor_def, linearStabilizerEntropy_def, linearStabilizerEntropy_def,
    stabilizerPurity_bipartiteTensor hA₁.1 hB₁.1, stabilizerPurity_bipartiteTensor hA₂.1 hB₂.1]
  have hA_lip : |stabilizerPurity ρA₂ - stabilizerPurity ρA₁| ≤ 4 * Real.sqrt 2 * ‖u₁ - u₂‖ := by
    simpa only [linearStabilizerEntropy_def, sub_sub_sub_cancel_left] using
      abs_linearStabilizerEntropy_pureStateDensity_sub_le hu₁ hu₂
  have hB_lip : |stabilizerPurity ρB₂ - stabilizerPurity ρB₁| ≤ 4 * Real.sqrt 2 * ‖v₁ - v₂‖ := by
    simpa only [linearStabilizerEntropy_def, sub_sub_sub_cancel_left] using
      abs_linearStabilizerEntropy_pureStateDensity_sub_le hv₁ hv₂
  have hbB₁ : |stabilizerPurity ρB₁| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hB₁.stabilizerPurity_pos], hB₁.stabilizerPurity_le_one⟩
  have hbA₂ : |stabilizerPurity ρA₂| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hA₂.stabilizerPurity_pos], hA₂.stabilizerPurity_le_one⟩
  rw [show (1 - stabilizerPurity ρA₁ * stabilizerPurity ρB₁) -
      (1 - stabilizerPurity ρA₂ * stabilizerPurity ρB₂) =
      (stabilizerPurity ρA₂ - stabilizerPurity ρA₁) * stabilizerPurity ρB₁ +
        stabilizerPurity ρA₂ * (stabilizerPurity ρB₂ - stabilizerPurity ρB₁) by ring]
  refine (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; exact (add_le_add
    (mul_le_of_le_one_right (abs_nonneg _) hbB₁)
    (mul_le_of_le_one_left (abs_nonneg _) hbA₂)).trans (by linarith))

private lemma finrank_realSum_qubitIdx (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (QubitIdx n ⊕ QubitIdx n)) = 2 * 2 ^ n ∧
    2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (QubitIdx n ⊕ QubitIdx n)) :=
  let h : Module.finrank ℝ (EuclideanSpace ℝ (QubitIdx n ⊕ QubitIdx n)) = 2 * 2 ^ n := by
    rw [finrank_euclideanSpace, Fintype.card_sum, card_qubitIdx]; ring
  ⟨h, by rw [h]; have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num); omega⟩

/-- **Exponential Lévy typicality on separable Schmidt orbits** (Section 4.1, lines 666–678):
for all $n_A, n_B \ge 0$, any embedding $\iota : \mathrm{QubitIdx}\,n_A \hookrightarrow
\mathrm{QubitIdx}\,n_B$, any $x_0 \in \mathrm{QubitIdx}\,n_A$, and any $\varepsilon \ge 0$,
$$\Pr_{U_A, U_B}\!\left(|M_{\mathrm{lin}}((U_A \otimes U_B)\rho_0(U_A \otimes U_B)^\dagger) -
\bar{M}(\rho_0)| \ge \varepsilon\right) \le (84 + e^{1764\pi})
\exp\!\left(-\frac{\min(d_A, d_B)\,\varepsilon^2}{294912\,\pi^2}\right).$$ -/
theorem haarProd_abs_linearSE_separable_sub_avgM_ge_le_exp (nA nB : ℕ)
    (ι : QubitIdx nA ↪ QubitIdx nB) (x₀ : QubitIdx nA) {ε : ℝ} (hε : 0 ≤ ε) :
    let ρ₀ := schmidtRefState ι (fun i ↦ if i = x₀ then (1 : ℝ) else 0)
    ((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
      (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))).real
        {p | ε ≤ |bipartiteStabilizerEntropy nA nB (bipartiteUnitaryConj p.1 p.2 ρ₀) -
          schmidtOrbitAvgM ρ₀|} ≤
      (84 + Real.exp (1764 * Real.pi)) *
        Real.exp (-(min ((2 : ℝ) ^ nA) ((2 : ℝ) ^ nB) * ε ^ 2) / (294912 * Real.pi ^ 2)) := by
  intro ρ₀
  let GA := Matrix.unitaryGroup (QubitIdx nA) ℂ; let GB := Matrix.unitaryGroup (QubitIdx nB) ℂ
  let EA := EuclideanSpace ℝ (QubitIdx nA ⊕ QubitIdx nA)
  let EB := EuclideanSpace ℝ (QubitIdx nB ⊕ QubitIdx nB)
  let _ := scUnitary (QubitIdx nA); let _ := scUnitary (QubitIdx nB)
  let u₀v : EuclideanSpace ℂ (QubitIdx nA) := EuclideanSpace.single x₀ 1
  let v₀v : EuclideanSpace ℂ (QubitIdx nB) := EuclideanSpace.single (ι x₀) 1
  let u₀ : Metric.sphere (0 : EuclideanSpace ℂ (QubitIdx nA)) 1 := ⟨u₀v, by simp [u₀v]⟩
  let v₀ : Metric.sphere (0 : EuclideanSpace ℂ (QubitIdx nB)) 1 := ⟨v₀v, by simp [v₀v]⟩
  have hρ₀_eq : ρ₀ = Matrix.pureStateDensity u₀v ⊗ₖ Matrix.pureStateDensity v₀v := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [ρ₀, schmidtRefState_apply, Matrix.kroneckerMap_apply, Matrix.pureStateDensity_apply,
      u₀v, v₀v, EuclideanSpace.single, PiLp.single_apply]
    by_cases ha₁ : a₁ = x₀ <;> by_cases ha₂ : a₂ = x₀ <;>
      by_cases hb₁ : b₁ = ι x₀ <;> by_cases hb₂ : b₂ = ι x₀ <;> simp [ha₁, ha₂, hb₁, hb₂]
  let ΦA := (complexToRealSumEquiv (QubitIdx nA)).unitSphereIsometryEquiv
  let ΦB := (complexToRealSumEquiv (QubitIdx nB)).unitSphereIsometryEquiv
  let φA := (complexToRealSumEquiv (QubitIdx nA)).symm
  let φB := (complexToRealSumEquiv (QubitIdx nB)).symm
  let gA : GA → Metric.sphere (0 : EA) 1 :=
    fun U ↦ ΦA (Matrix.UnitaryGroup.toLinearIsometryEquiv U • u₀)
  let gB : GB → Metric.sphere (0 : EB) 1 :=
    fun U ↦ ΦB (Matrix.UnitaryGroup.toLinearIsometryEquiv U • v₀)
  let g : GA × GB → SumMetricProd (Metric.sphere (0 : EA) 1) (Metric.sphere (0 : EB) 1) :=
    fun p ↦ SumMetricProd.ofProd (gA p.1, gB p.2)
  let f : SumMetricProd (Metric.sphere (0 : EA) 1) (Metric.sphere (0 : EB) 1) → ℝ := fun q ↦
    bipartiteStabilizerEntropy nA nB
      (Matrix.pureStateDensity (φA (q.fst : EA)) ⊗ₖ Matrix.pureStateDensity (φB (q.snd : EB)))
  have hf_eq (p : GA × GB) :
      f (g p) = bipartiteStabilizerEntropy nA nB (bipartiteUnitaryConj p.1 p.2 ρ₀) := by
    have hA : φA ((g p).fst : EA) = Matrix.UnitaryGroup.toLinearIsometryEquiv p.1 u₀v := by
      dsimp only [g, gA, ΦA, φA]; rw [SumMetricProd.fst_ofProd,
        LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
        LinearIsometryEquiv.coe_smul_unitSphere, LinearIsometryEquiv.symm_apply_apply]
    have hB : φB ((g p).snd : EB) = Matrix.UnitaryGroup.toLinearIsometryEquiv p.2 v₀v := by
      dsimp only [g, gB, ΦB, φB]; rw [SumMetricProd.snd_ofProd,
        LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
        LinearIsometryEquiv.coe_smul_unitSphere, LinearIsometryEquiv.symm_apply_apply]
    dsimp only [f]
    rw [hA, hB, ← unitaryConj_pureStateDensity, ← unitaryConj_pureStateDensity,
      bipartiteUnitaryConj_def, hρ₀_eq, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, unitaryConj_def, unitaryConj_def]
  let L : ℝ≥0 := ⟨4 * Real.sqrt 2, by positivity⟩
  have hf_lip : LipschitzWith L f := LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
    rw [Real.dist_eq, SumMetricProd.dist_eq]
    refine (abs_linearSE_bipartiteTensor_pureStateDensity_sub_le
      ((φA.norm_map _).trans (mem_sphere_zero_iff_norm.mp q₁.fst.2))
      ((φA.norm_map _).trans (mem_sphere_zero_iff_norm.mp q₂.fst.2))
      ((φB.norm_map _).trans (mem_sphere_zero_iff_norm.mp q₁.snd.2))
      ((φB.norm_map _).trans (mem_sphere_zero_iff_norm.mp q₂.snd.2))).trans_eq ?_
    simp only [← map_sub, φA.norm_map, φB.norm_map, ← dist_eq_norm, Subtype.dist_eq]; rfl
  have hgA_m : Measurable gA := (ΦA.continuous.comp
    (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.comp
      (continuous_id.prodMk continuous_const))).measurable
  have hgB_m : Measurable gB := (ΦB.continuous.comp
    (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.comp
      (continuous_id.prodMk continuous_const))).measurable
  have hof : Measurable (SumMetricProd.ofProd : Metric.sphere (0 : EA) 1 ×
      Metric.sphere (0 : EB) 1 → _) := (SumMetricProd.measurableEquivProd _ _).symm.measurable
  have hg_m : Measurable g := hof.comp (hgA_m.prodMap hgB_m)
  let σP := SumMetricProd.prodMeasure (TauCeti.Probability.uniformSphereMeasure EA)
    (TauCeti.Probability.uniformSphereMeasure EB)
  have hmap : ((TauCeti.haarProb GA).prod (TauCeti.haarProb GB)).map g = σP := by
    change ((TauCeti.haarProb GA).prod (TauCeti.haarProb GB)).map
      (SumMetricProd.ofProd ∘ Prod.map gA gB) = σP
    rw [← Measure.map_map hof (hgA_m.prodMap hgB_m), ← Measure.map_prod_map _ _ hgA_m hgB_m,
      map_haarProb_unitaryGroup_eq_uniformSphereMeasure u₀,
      map_haarProb_unitaryGroup_eq_uniformSphereMeasure v₀]; rfl
  have hf_int : Integrable f σP :=
    let _ := (SumMetricProd.homeomorphProd (Metric.sphere (0 : EA) 1)
      (Metric.sphere (0 : EB) 1)).symm.compactSpace
    hf_lip.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmean : ∫ q, f q ∂σP = schmidtOrbitAvgM ρ₀ := by
    rw [← hmap, integral_map hg_m.aemeasurable hf_lip.continuous.aestronglyMeasurable]
    simp_rw [hf_eq, schmidtOrbitAvgM_def, schmidtOrbitAvg_def]; rfl
  obtain ⟨hdimA_eq, hdimA⟩ := finrank_realSum_qubitIdx nA
  obtain ⟨hdimB_eq, hdimB⟩ := finrank_realSum_qubitIdx nB
  let k : ℝ := min ((2 : ℝ) ^ nA) ((2 : ℝ) ^ nB) / (2304 * Real.pi ^ 2)
  have hlevy_P' (s : ℝ) (hs : 0 ≤ s)
      (A : Set (SumMetricProd (Metric.sphere (0 : EA) 1) (Metric.sphere (0 : EB) 1)))
      (hA : 1 / 2 ≤ σP.real A) :
      σP.real (Metric.thickening s A)ᶜ ≤ 42 * Real.exp (-k * s ^ 2) := by
    refine (prodMeasure_sumMetricProd_thickening_compl_le
      (C₁ := 6) (C₂ := 6) (w₁ := 2 * (2 : ℝ) ^ nA) (w₂ := 2 * (2 : ℝ) ^ nB)
      (c₁ := 1 / (128 * Real.pi ^ 2)) (c₂ := 1 / (128 * Real.pi ^ 2)) (by norm_num)
      (by positivity) (by positivity) (by norm_num) (by positivity) (by positivity)
      (fun t ht B hB ↦ (uniformSphereMeasure_thickening_compl_le hdimA hB ht).trans_eq
        (by congr 1; rw [hdimA_eq]; push_cast; ring))
      (fun t ht D hD ↦ (uniformSphereMeasure_thickening_compl_le hdimB hD ht).trans_eq
        (by congr 1; rw [hdimB_eq]; push_cast; ring)) hs hA).trans_eq ?_
    rw [min_self, ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [k]; congr 1 <;> ring
  have hconc := lipschitz_mean_concentration_of_levyThickening (μ := σP) (C := 42) (k := k)
    (L := L) (by norm_num) (div_pos (lt_min (by positivity) (by positivity)) (by positivity))
    (NNReal.coe_pos.mp (by change (0 : ℝ) < 4 * Real.sqrt 2; positivity))
    hf_lip hf_int hlevy_P' hε
  rw [hmean] at hconc
  let T : Set (SumMetricProd (Metric.sphere (0 : EA) 1) (Metric.sphere (0 : EB) 1)) :=
    {q | ε ≤ |f q - schmidtOrbitAvgM ρ₀|}
  have hT_meas : MeasurableSet T :=
    (isClosed_le continuous_const (hf_lip.continuous.sub continuous_const).abs).measurableSet
  have hpre : g ⁻¹' T = {p : GA × GB | ε ≤ |bipartiteStabilizerEntropy nA nB
      (bipartiteUnitaryConj p.1 p.2 ρ₀) - schmidtOrbitAvgM ρ₀|} := by
    ext p; simp only [mem_preimage, mem_ofPred_eq, T, hf_eq]
  rw [measureReal_def, ← hpre, ← Measure.map_apply hg_m hT_meas, hmap, ← measureReal_def]
  refine hconc.trans_eq ?_
  rw [show (L : ℝ) ^ 2 = 32 by
    change (4 * Real.sqrt 2) ^ 2 = 32; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  dsimp only [k]; congr 1 <;> [norm_num; (congr 1; ring)]

/-! ### Part 4: Exponential Lévy Typicality on Arbitrary Schmidt Orbits -/

private lemma pureStateDensity_bipartiteUnitaryConj_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (UA : Matrix.unitaryGroup α ℂ) (UB : Matrix.unitaryGroup β ℂ)
    (v : EuclideanSpace ℂ (α × β)) :
    bipartiteUnitaryConj UA UB (Matrix.pureStateDensity v) = Matrix.pureStateDensity
      (WithLp.toLp 2 (((UA : Matrix α α ℂ) ⊗ₖ (UB : Matrix β β ℂ)) *ᵥ v.ofLp)) := by
  ext x y
  simp only [bipartiteUnitaryConj_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.pureStateDensity_apply, Matrix.mulVec, dotProduct, star_sum, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma abs_bipartiteStabilizerEntropy_pureStateDensity_sub_le {nA nB : ℕ}
    {w₁ w₂ : EuclideanSpace ℂ (QubitIdx nA × QubitIdx nB)} (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) :
    |bipartiteStabilizerEntropy nA nB (Matrix.pureStateDensity w₁) -
        bipartiteStabilizerEntropy nA nB (Matrix.pureStateDensity w₂)| ≤
      4 * Real.sqrt 2 * ‖w₁ - w₂‖ := by
  let E := euclideanSpaceCongr (qubitSplitEquiv nA nB).symm
  have hre (w) : Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm
      (Matrix.pureStateDensity w) = Matrix.pureStateDensity (E w) := by
    ext i j; simp [E, euclideanSpaceCongr, Matrix.pureStateDensity_apply]
  rw [bipartiteStabilizerEntropy_def, bipartiteStabilizerEntropy_def, hre w₁, hre w₂,
    ← E.norm_map (w₁ - w₂), map_sub]
  exact abs_linearStabilizerEntropy_pureStateDensity_sub_le
    (by rw [E.norm_map, hw₁]) (by rw [E.norm_map, hw₂])

/-- **Exponential Lévy typicality on arbitrary Schmidt orbits** (Section 4.1, lines 666–678):
for all $n_A, n_B \ge 0$, every bipartite pure state $\rho$, and every $\varepsilon \ge 0$,
$$\Pr_{U_A, U_B}\!\left(|M_{\mathrm{lin}}((U_A \otimes U_B)\rho(U_A \otimes U_B)^\dagger) -
\bar{M}(\rho)| \ge \varepsilon\right) \le 2 \exp\!\left(-\frac{\min(d_A, d_B)\,\varepsilon^2}
{256 (1 + \pi^2 / 8)}\right).$$ -/
theorem haarProd_abs_bipartiteStabilizerEntropy_sub_avgM_ge_le_exp (nA nB : ℕ)
    {ρ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ}
    (hρ : IsPureStateMatrix ρ) {ε : ℝ} (hε : 0 ≤ ε) :
    ((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
      (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))).real
        {p | ε ≤ |bipartiteStabilizerEntropy nA nB (bipartiteUnitaryConj p.1 p.2 ρ) -
          schmidtOrbitAvgM ρ|} ≤
      2 * Real.exp (-(min ((2 : ℝ) ^ nA) ((2 : ℝ) ^ nB) * ε ^ 2) /
        (256 * (1 + Real.pi ^ 2 / 8))) := by
  obtain ⟨v, hv_norm, rfl⟩ := hρ.exists_pureStateDensity
  let GA := Matrix.unitaryGroup (QubitIdx nA) ℂ; let GB := Matrix.unitaryGroup (QubitIdx nB) ℂ
  let F : GA × GB → ℝ := fun p ↦
    bipartiteStabilizerEntropy nA nB (bipartiteUnitaryConj p.1 p.2 (Matrix.pureStateDensity v))
  let vec (UA : GA) (UB : GB) : EuclideanSpace ℂ (QubitIdx nA × QubitIdx nB) :=
    WithLp.toLp 2 (((UA : Matrix (QubitIdx nA) (QubitIdx nA) ℂ) ⊗ₖ
      (UB : Matrix (QubitIdx nB) (QubitIdx nB) ℂ)) *ᵥ v.ofLp)
  have hvec_norm (UA : GA) (UB : GB) : ‖vec UA UB‖ = 1 :=
    (norm_toLp_kronecker_unitary_mulVec UA UB v).trans hv_norm
  have hF_eq (UA : GA) (UB : GB) :
      F (UA, UB) = bipartiteStabilizerEntropy nA nB (Matrix.pureStateDensity (vec UA UB)) := by
    dsimp only [F, vec]; rw [pureStateDensity_bipartiteUnitaryConj_eq]
  have hlipA (UA₁ UA₂ : GA) (UB : GB) : |F (UA₁, UB) - F (UA₂, UB)| ≤ (4 * Real.sqrt 2) *
      PaperLib.Probability.frobeniusNorm ((UA₁ : Matrix (QubitIdx nA) (QubitIdx nA) ℂ) -
        (UA₂ : Matrix (QubitIdx nA) (QubitIdx nA) ℂ)) := by
    rw [hF_eq UA₁ UB, hF_eq UA₂ UB]
    refine (abs_bipartiteStabilizerEntropy_pureStateDensity_sub_le (hvec_norm UA₁ UB)
      (hvec_norm UA₂ UB)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h := norm_toLp_kronecker_unitary_mulVec_sub_left UA₁ UA₂ UB v
    rwa [hv_norm, mul_one] at h
  have hlipB (UA : GA) (UB₁ UB₂ : GB) : |F (UA, UB₁) - F (UA, UB₂)| ≤ (4 * Real.sqrt 2) *
      PaperLib.Probability.frobeniusNorm ((UB₁ : Matrix (QubitIdx nB) (QubitIdx nB) ℂ) -
        (UB₂ : Matrix (QubitIdx nB) (QubitIdx nB) ℂ)) := by
    rw [hF_eq UA UB₁, hF_eq UA UB₂]
    refine (abs_bipartiteStabilizerEntropy_pureStateDensity_sub_le (hvec_norm UA UB₁)
      (hvec_norm UA UB₂)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h := norm_toLp_kronecker_unitary_mulVec_sub_right UA UB₁ UB₂ v
    rwa [hv_norm, mul_one] at h
  have hmean : ∫ q : GA × GB, F q ∂((TauCeti.haarProb GA).prod (TauCeti.haarProb GB)) =
      schmidtOrbitAvgM (Matrix.pureStateDensity v) := by
    rw [schmidtOrbitAvgM_def, schmidtOrbitAvg_def]
  have hconc := unitaryHaar_prod_concentration F
    (continuous_bipartiteStabilizerEntropy_conj (Matrix.pureStateDensity v))
    (by positivity : 0 < 4 * Real.sqrt 2) hlipA hlipB hε
  dsimp only at hconc hmean; rw [hmean] at hconc
  refine hconc.trans_eq ?_
  simp only [card_qubitIdx, Nat.cast_pow, Nat.cast_ofNat]
  congr 2; rw [show (4 * Real.sqrt 2) ^ 2 = 32 by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]; ring

/-- **Exponential Lévy typicality on arbitrary Schmidt reference states** (Section 4.1,
lines 666–678): for all $n_A, n_B \ge 0$, any embedding $\iota$, any normalized Schmidt spectrum
$\lambda$ ($\lambda_i \ge 0$, $\sum_i \lambda_i = 1$), and any $\varepsilon \ge 0$,
$$\Pr_{U_A, U_B}\!\left(|M_{\mathrm{lin}}((U_A \otimes U_B)\psi^{\boldsymbol{\lambda}}
(U_A \otimes U_B)^\dagger) - \bar{M}(\boldsymbol{\lambda})| \ge \varepsilon\right) \le
2 \exp\!\left(-\frac{\min(d_A, d_B)\,\varepsilon^2}{256 (1 + \pi^2 / 8)}\right).$$ -/
theorem haarProd_abs_linearSE_schmidtRef_sub_avgM_ge_le_exp {nA nB : ℕ}
    (ι : QubitIdx nA ↪ QubitIdx nB) {lam : QubitIdx nA → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    let ρ₀ := schmidtRefState ι lam
    ((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
      (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))).real
        {p | ε ≤ |bipartiteStabilizerEntropy nA nB (bipartiteUnitaryConj p.1 p.2 ρ₀) -
          schmidtOrbitAvgM ρ₀|} ≤
      2 * Real.exp (-(min ((2 : ℝ) ^ nA) ((2 : ℝ) ^ nB) * ε ^ 2) /
        (256 * (1 + Real.pi ^ 2 / 8))) :=
  haarProd_abs_bipartiteStabilizerEntropy_sub_avgM_ge_le_exp nA nB
    (isPureStateMatrix_schmidtRefState ι hnonneg hsum) hε

end Papers.arxiv_2501_19261
