module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Nelson, Behrouz Farhang-Boroujeny,
   "Theoretical Analysis of Multi-coding with Arbitrary Correlations Among the Codes",
   arXiv:2503.07765 (v3), https://arxiv.org/abs/2503.07765. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07765.Basic
public import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Quasi-Biorthogonal Multi-Coding and Monte Carlo Integration

This module formalizes the symbol error probability analysis for quasi-biorthogonal signaling
(where the $M$-ary code alphabet $\{\mathbf{s}_0, \dots, \mathbf{s}_{M-1}\}$ is extended with
its antipodal negatives $\{-\mathbf{s}_0, \dots, -\mathbf{s}_{M-1}\}$ to form $2M$ symbols) and
the Monte Carlo integration estimator with Chebyshev sample-complexity bounds.

## Main declarations

- `Papers.arxiv_2503_07765.quasiBiorthoDecisionRegionPlus` and
  `Papers.arxiv_2503_07765.quasiBiorthoDecisionRegionMinus`: maximum-likelihood (ML) decision
  regions for $+\mathbf{s}_i$ and $-\mathbf{s}_i$, together with measurability and pairwise
  disjointness across all $2M$ symbols (`quasiBiorthoDecisionRegion_pairwiseDisjoint`).
- `Papers.arxiv_2503_07765.quasiBiorthoCorrectProbPlus`,
  `Papers.arxiv_2503_07765.quasiBiorthoCorrectProbMinus`, and
  `Papers.arxiv_2503_07765.quasiBiorthoErrorProb`: conditional correct-detection probabilities,
  antipodal symmetry (`quasiBiorthoCorrectProb_antipodal_symm`), and average symbol error
  probability (`quasiBiorthoErrorProb_eq_one_sub_avg`).
- `Papers.arxiv_2503_07765.iteratedIntegralBiortho` and
  `Papers.arxiv_2503_07765.quasiBiorthoCorrectProb_eq_iteratedIntegral`: representation of
  $P_{c|\mathbf{s}_i}$ as an $M$-fold iterated standard-normal integral with affine integration
  bounds determined by the thin QR factor $\mathbf{R}$ of $\mathbf{S}_i$.
- `Papers.arxiv_2503_07765.quasiBiorthoCorrectProb_orth` and
  `Papers.arxiv_2503_07765.quasiBiorthoErrorProb_orth`: specialization to biorthogonal
  signaling when $\{\mathbf{s}_0, \dots, \mathbf{s}_{M-1}\}$ is orthonormal.
- `Papers.arxiv_2503_07765.mcSampleSpace`, `Papers.arxiv_2503_07765.mcSampleMeasure`,
  `Papers.arxiv_2503_07765.mcIndicator`, `Papers.arxiv_2503_07765.mcSymbolEstimator`, and
  `Papers.arxiv_2503_07765.mcEstimator`: Monte Carlo estimator $G$ for $P_c = 1 - P_e$, its
  expectation (`integral_mcEstimator`), exact variance (`variance_mcEstimator`), error-probability
  variance bound (`variance_mcEstimator_le_errorProb`), Chebyshev concentration bounds
  (`mcEstimator_chebyshev`, `mcEstimator_chebyshev_errorProb`), and sample-complexity identities
  (`mcSampleCount_formula`, `mcSampleCount_ortho_overestimate`, `mcSampleCount_numerical`).

## Source correspondence

Formalizes Section III (`sec:quasi-biortho`, equations (33)–(34) and (36)–(43)) and Section IV
(`sec:mc_evaluation`, equations (44)–(56)) in `non_ortho.tex`
(`arXiv:2503.07765v3`), proved under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_07765

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace NNReal MatrixOrder Matrix.Norms.L2Operator

/-! ### Quasi-biorthogonal ML decision regions and antipodal symmetry -/

/-- The strict maximum-likelihood (ML) decision region
$D_i^+ = \{\mathbf{x} \in \mathbb{R}^L : \mathbf{s}_i^{\mathsf{T}}\mathbf{x} > 0 \text{ and }
\forall j \ne i,\, |\mathbf{s}_j^{\mathsf{T}}\mathbf{x}| < \mathbf{s}_i^{\mathsf{T}}\mathbf{x}\}$
for the positive symbol $+\mathbf{s}_i$ in quasi-biorthogonal signaling. -/
def quasiBiorthoDecisionRegionPlus {L M : ℕ} (s : Fin M → EuclideanSpace ℝ (Fin L))
    (i : Fin M) : Set (EuclideanSpace ℝ (Fin L)) :=
  {x | 0 < ⟪s i, x⟫_ℝ ∧ ∀ j : Fin M, j ≠ i → |⟪s j, x⟫_ℝ| < ⟪s i, x⟫_ℝ}

lemma quasiBiorthoDecisionRegionPlus_def {L M : ℕ} (s : Fin M → EuclideanSpace ℝ (Fin L))
    (i : Fin M) :
    quasiBiorthoDecisionRegionPlus s i =
      {x | 0 < ⟪s i, x⟫_ℝ ∧ ∀ j : Fin M, j ≠ i → |⟪s j, x⟫_ℝ| < ⟪s i, x⟫_ℝ} := rfl

/-- The strict maximum-likelihood (ML) decision region
$D_i^- = \{\mathbf{x} \in \mathbb{R}^L : \mathbf{s}_i^{\mathsf{T}}\mathbf{x} < 0 \text{ and }
\forall j \ne i,\, |\mathbf{s}_j^{\mathsf{T}}\mathbf{x}| < -\mathbf{s}_i^{\mathsf{T}}\mathbf{x}\}$
for the negated symbol $-\mathbf{s}_i$ in quasi-biorthogonal signaling. -/
def quasiBiorthoDecisionRegionMinus {L M : ℕ} (s : Fin M → EuclideanSpace ℝ (Fin L))
    (i : Fin M) : Set (EuclideanSpace ℝ (Fin L)) :=
  {x | ⟪s i, x⟫_ℝ < 0 ∧ ∀ j : Fin M, j ≠ i → |⟪s j, x⟫_ℝ| < -⟪s i, x⟫_ℝ}

lemma quasiBiorthoDecisionRegionMinus_def {L M : ℕ} (s : Fin M → EuclideanSpace ℝ (Fin L))
    (i : Fin M) :
    quasiBiorthoDecisionRegionMinus s i =
      {x | ⟪s i, x⟫_ℝ < 0 ∧ ∀ j : Fin M, j ≠ i → |⟪s j, x⟫_ℝ| < -⟪s i, x⟫_ℝ} := rfl

private lemma mem_quasiBiorthoDecisionRegionMinus_iff_neg_mem_plus {L M : ℕ}
    (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) (x : EuclideanSpace ℝ (Fin L)) :
    x ∈ quasiBiorthoDecisionRegionMinus s i ↔ -x ∈ quasiBiorthoDecisionRegionPlus s i := by
  simp only [quasiBiorthoDecisionRegionMinus, quasiBiorthoDecisionRegionPlus, Set.mem_ofPred_eq,
    inner_neg_right, abs_neg, Left.neg_pos_iff]

lemma measurableSet_quasiBiorthoDecisionRegionPlus {L M : ℕ}
    (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) :
    MeasurableSet (quasiBiorthoDecisionRegionPlus s i) := by
  have h_eq : quasiBiorthoDecisionRegionPlus s i =
      {x | 0 < ⟪s i, x⟫_ℝ} ∩
        ⋂ (j : Fin M) (_ : j ≠ i), {x | |⟪s j, x⟫_ℝ| < ⟪s i, x⟫_ℝ} := by
    ext x
    simp [quasiBiorthoDecisionRegionPlus]
  rw [h_eq]
  refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_)
  · exact (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet
  · exact (isOpen_lt (continuous_const.inner continuous_id).abs
      (continuous_const.inner continuous_id)).measurableSet

lemma measurableSet_quasiBiorthoDecisionRegionMinus {L M : ℕ}
    (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) :
    MeasurableSet (quasiBiorthoDecisionRegionMinus s i) := by
  have h_pre : quasiBiorthoDecisionRegionMinus s i =
      (fun x : EuclideanSpace ℝ (Fin L) ↦ -x) ⁻¹' quasiBiorthoDecisionRegionPlus s i := by
    ext x
    exact mem_quasiBiorthoDecisionRegionMinus_iff_neg_mem_plus s i x
  rw [h_pre]
  exact (measurableSet_quasiBiorthoDecisionRegionPlus s i).preimage measurable_neg

/-- The $2M$ strict quasi-biorthogonal decision regions $D_0^+, \dots, D_{M-1}^+,
D_0^-, \dots, D_{M-1}^-$ are pairwise disjoint. -/
theorem quasiBiorthoDecisionRegion_pairwiseDisjoint {L M : ℕ}
    (s : Fin M → EuclideanSpace ℝ (Fin L)) :
    (∀ i j : Fin M,
      Disjoint (quasiBiorthoDecisionRegionPlus s i) (quasiBiorthoDecisionRegionMinus s j)) ∧
    (∀ i j : Fin M, i ≠ j →
      Disjoint (quasiBiorthoDecisionRegionPlus s i) (quasiBiorthoDecisionRegionPlus s j)) ∧
    (∀ i j : Fin M, i ≠ j →
      Disjoint (quasiBiorthoDecisionRegionMinus s i) (quasiBiorthoDecisionRegionMinus s j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [Set.disjoint_left]
    intro x hxi hxj
    by_cases hij : i = j
    · subst hij
      linarith [hxi.1, hxj.1]
    · have h1 := hxi.2 j (Ne.symm hij)
      have h2 := hxj.2 i hij
      have h3 : ⟪s i, x⟫_ℝ ≤ |⟪s i, x⟫_ℝ| := le_abs_self _
      have h4 : -⟪s j, x⟫_ℝ ≤ |⟪s j, x⟫_ℝ| := neg_le_abs _
      linarith
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have h1 := hxi.2 j (Ne.symm hij)
    have h2 := hxj.2 i hij
    have h3 : ⟪s i, x⟫_ℝ ≤ |⟪s i, x⟫_ℝ| := le_abs_self _
    have h4 : ⟪s j, x⟫_ℝ ≤ |⟪s j, x⟫_ℝ| := le_abs_self _
    linarith
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have h1 := hxi.2 j (Ne.symm hij)
    have h2 := hxj.2 i hij
    have h3 : -⟪s i, x⟫_ℝ ≤ |⟪s i, x⟫_ℝ| := neg_le_abs _
    have h4 : -⟪s j, x⟫_ℝ ≤ |⟪s j, x⟫_ℝ| := neg_le_abs _
    linarith

/-- Probability $P_{c|+\mathbf{s}_i}$ of correct symbol detection when $+\mathbf{s}_i$ is
transmitted in a quasi-biorthogonal multi-code system. -/
noncomputable def quasiBiorthoCorrectProbPlus {L M : ℕ} (energy noisePSD : ℝ)
    (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) : ℝ :=
  (awgnReceivedMeasure energy noisePSD (s i)).real (quasiBiorthoDecisionRegionPlus s i)

lemma quasiBiorthoCorrectProbPlus_def {L M : ℕ} (energy noisePSD : ℝ)
    (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) :
    quasiBiorthoCorrectProbPlus energy noisePSD s i =
      (awgnReceivedMeasure energy noisePSD (s i)).real (quasiBiorthoDecisionRegionPlus s i) := rfl

/-- Probability $P_{c|-\mathbf{s}_i}$ of correct symbol detection when $-\mathbf{s}_i$ is
transmitted in a quasi-biorthogonal multi-code system. -/
noncomputable def quasiBiorthoCorrectProbMinus {L M : ℕ} (energy noisePSD : ℝ)
    (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) : ℝ :=
  (awgnReceivedMeasure energy noisePSD (-s i)).real (quasiBiorthoDecisionRegionMinus s i)

lemma quasiBiorthoCorrectProbMinus_def {L M : ℕ} (energy noisePSD : ℝ)
    (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) :
    quasiBiorthoCorrectProbMinus energy noisePSD s i =
      (awgnReceivedMeasure energy noisePSD (-s i)).real
        (quasiBiorthoDecisionRegionMinus s i) := rfl

/-- Average symbol error probability
$P_e = 1 - \frac{1}{2M}\sum_{i=0}^{M-1} (P_{c|+\mathbf{s}_i} + P_{c|-\mathbf{s}_i})$
for equiprobable $2M$-ary quasi-biorthogonal signaling. -/
noncomputable def quasiBiorthoErrorProb {L M : ℕ} (energy noisePSD : ℝ)
    (s : Fin M → EuclideanSpace ℝ (Fin L)) : ℝ :=
  1 - (1 / (2 * (M : ℝ))) * ∑ i : Fin M,
    (quasiBiorthoCorrectProbPlus energy noisePSD s i +
      quasiBiorthoCorrectProbMinus energy noisePSD s i)

lemma quasiBiorthoErrorProb_def {L M : ℕ} (energy noisePSD : ℝ)
    (s : Fin M → EuclideanSpace ℝ (Fin L)) :
    quasiBiorthoErrorProb energy noisePSD s =
      1 - (1 / (2 * (M : ℝ))) * ∑ i : Fin M,
        (quasiBiorthoCorrectProbPlus energy noisePSD s i +
          quasiBiorthoCorrectProbMinus energy noisePSD s i) := rfl

private lemma multivariateGaussian_map_neg {L : ℕ} (m : EuclideanSpace ℝ (Fin L))
    (S : Matrix (Fin L) (Fin L) ℝ) :
    (multivariateGaussian m S).map (fun x : EuclideanSpace ℝ (Fin L) ↦ -x) =
      multivariateGaussian (-m) S := by
  let negIso : EuclideanSpace ℝ (Fin L) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin L) :=
    LinearIsometryEquiv.neg ℝ
  have h1 : (Neg.neg : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)) ∘
      (fun x ↦ m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x) =
      (fun x ↦ -m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x) ∘ negIso := by
    ext x k
    simp [negIso, neg_add_rev, add_comm]
  rw [multivariateGaussian, Measure.map_map measurable_neg (by fun_prop), h1,
    ← Measure.map_map (by fun_prop) negIso.continuous.measurable, stdGaussian_map negIso,
    ← multivariateGaussian]

/-- Antipodal symmetry of quasi-biorthogonal conditional detection probabilities:
$P_{c|-\mathbf{s}_i} = P_{c|+\mathbf{s}_i}$. -/
theorem quasiBiorthoCorrectProb_antipodal_symm {L M : ℕ} (energy noisePSD : ℝ)
    (s : Fin M → EuclideanSpace ℝ (Fin L)) (i : Fin M) :
    quasiBiorthoCorrectProbMinus energy noisePSD s i =
      quasiBiorthoCorrectProbPlus energy noisePSD s i := by
  have h_meas_eq : (awgnReceivedMeasure energy noisePSD (-s i)).map (fun x ↦ -x) =
      awgnReceivedMeasure energy noisePSD (s i) := by
    change (multivariateGaussian (√energy • (-s i))
        ((noisePSD / 2) • (1 : Matrix (Fin L) (Fin L) ℝ))).map (fun x ↦ -x) =
      multivariateGaussian (√energy • s i)
        ((noisePSD / 2) • (1 : Matrix (Fin L) (Fin L) ℝ))
    rw [smul_neg, multivariateGaussian_map_neg, neg_neg]
  have h_pre : (fun x : EuclideanSpace ℝ (Fin L) ↦ -x) ⁻¹' quasiBiorthoDecisionRegionPlus s i =
      quasiBiorthoDecisionRegionMinus s i := by
    ext x
    exact (mem_quasiBiorthoDecisionRegionMinus_iff_neg_mem_plus s i x).symm
  simp only [quasiBiorthoCorrectProbPlus, quasiBiorthoCorrectProbMinus]
  rw [← h_meas_eq, map_measureReal_apply measurable_neg
    (measurableSet_quasiBiorthoDecisionRegionPlus s i), h_pre]

/-- Simplified average symbol error probability for quasi-biorthogonal signaling:
$P_e = 1 - \frac{1}{M}\sum_{i=0}^{M-1} P_{c|+\mathbf{s}_i}$. -/
theorem quasiBiorthoErrorProb_eq_one_sub_avg {L M : ℕ} (energy noisePSD : ℝ)
    (s : Fin M → EuclideanSpace ℝ (Fin L)) :
    quasiBiorthoErrorProb energy noisePSD s =
      1 - (1 / (M : ℝ)) * ∑ i : Fin M, quasiBiorthoCorrectProbPlus energy noisePSD s i := by
  simp only [quasiBiorthoErrorProb, quasiBiorthoCorrectProb_antipodal_symm, ← two_mul,
    ← Finset.mul_sum]
  ring

/-! ### Iterated standard-normal integral for quasi-biorthogonal signaling -/

/-- Recursive $M$-fold iterated standard-normal integral
$\int_{-\sqrt{2\gamma}}^{\infty} f(v_0) \int_{l'_1(v_0)}^{u'_1(v_0)} f(v_1) \cdots
\int_{l'_{M-1}(v_0,\dots,v_{M-2})}^{u'_{M-1}(v_0,\dots,v_{M-2})} f(v_{M-1})\,dv_{M-1}\cdots dv_0$
representing the quasi-biorthogonal conditional correct-detection probability $P_{c|\mathbf{s}_i}$
at signal-to-noise ratio $\gamma = \mathcal{E}/N_0$. -/
noncomputable def iteratedIntegralBiortho {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (snr : ℝ) :
    (k : ℕ) → (hk : k ≤ M) → (Fin k → ℝ) → ℝ
  | k, hk, v =>
    if hkM : k = M then
      1
    else
      have hk_lt : k < M := Nat.lt_of_le_of_ne hk hkM
      if hk0 : k = 0 then
        ∫ v₀ in Set.Ioi (-√(2 * snr)),
          stdNormalPDF v₀ * iteratedIntegralBiortho R snr (k + 1) hk_lt (fun _ ↦ v₀)
      else
        have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        ∫ vk in Set.Ioo (stdNormalLowerBound R snr ⟨k, hk_lt⟩ hk_pos v)
            (stdNormalUpperBound R snr ⟨k, hk_lt⟩ hk_pos v),
          stdNormalPDF vk * iteratedIntegralBiortho R snr (k + 1) hk_lt (Fin.snoc v vk)
termination_by k => M - k

private lemma iteratedIntegralBiortho_self {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (snr : ℝ)
    (hk : M ≤ M) (v : Fin M → ℝ) :
    iteratedIntegralBiortho R snr M hk v = 1 := by
  rw [iteratedIntegralBiortho]
  simp

private lemma iteratedIntegralBiortho_zero {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (snr : ℝ)
    (hM : 0 < M) (v : Fin 0 → ℝ) :
    iteratedIntegralBiortho R snr 0 (Nat.zero_le M) v =
      ∫ v₀ in Set.Ioi (-√(2 * snr)),
        stdNormalPDF v₀ * iteratedIntegralBiortho R snr 1 hM (fun _ ↦ v₀) := by
  rw [iteratedIntegralBiortho]
  simp [hM.ne]

private lemma iteratedIntegralBiortho_succ {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (snr : ℝ)
    {k : ℕ} (hk_pos : 0 < k) (hk_lt : k < M) (v : Fin k → ℝ) :
    iteratedIntegralBiortho R snr k hk_lt.le v =
      ∫ vk in Set.Ioo (stdNormalLowerBound R snr ⟨k, hk_lt⟩ hk_pos v)
          (stdNormalUpperBound R snr ⟨k, hk_lt⟩ hk_pos v),
        stdNormalPDF vk * iteratedIntegralBiortho R snr (k + 1) hk_lt (Fin.snoc v vk) := by
  rw [iteratedIntegralBiortho]
  simp [hk_lt.ne, hk_pos.ne']

private def appendPrefix {M k : ℕ} (_hk : k ≤ M) (w : Fin k → ℝ) (u : Fin (M - k) → ℝ) :
    Fin M → ℝ :=
  fun i ↦ if hi : i.1 < k then w ⟨i.1, hi⟩
    else u ⟨i.1 - k, Nat.sub_lt_sub_right (Nat.not_lt.mp hi) i.2⟩

private lemma appendPrefix_zero {M : ℕ} (w : Fin 0 → ℝ) (u : Fin M → ℝ) :
    appendPrefix (Nat.zero_le M) w u = u := by
  ext i
  simp [appendPrefix]

private lemma appendPrefix_cons_eq_snoc {M k : ℕ} (hk_lt : k < M) (w : Fin k → ℝ)
    {n : ℕ} (hn : n + 1 = M - k) (a : ℝ) (u' : Fin n → ℝ) :
    appendPrefix hk_lt.le w ((Fin.cons a u') ∘ (finCongr hn).symm) =
      appendPrefix hk_lt (Fin.snoc w a)
        (u' ∘ (finCongr (by omega : n = M - (k + 1))).symm) := by
  ext i
  simp only [appendPrefix, Function.comp_apply, finCongr_symm_apply]
  by_cases hik : i.1 < k
  · have hik1 : i.1 < k + 1 := Nat.lt_succ_of_lt hik
    simp only [hik, hik1, ↓reduceDIte]
    have hidx : (⟨i.1, hik1⟩ : Fin (k + 1)) = (⟨i.1, hik⟩ : Fin k).castSucc := Fin.ext rfl
    rw [hidx, Fin.snoc_castSucc]
  · by_cases hiek : i.1 = k
    · have hik1 : i.1 < k + 1 := by omega
      have hsub : i.1 - k = 0 := by omega
      simp only [hik, hik1, ↓reduceDIte]
      have hidx0 : Fin.cast hn.symm ⟨i.1 - k, by omega⟩ = 0 := Fin.ext hsub
      have hidxk : (⟨i.1, hik1⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hiek
      rw [hidx0, Fin.cons_zero, hidxk, Fin.snoc_last]
    · have hik1 : ¬ (i.1 < k + 1) := by omega
      have hsub : i.1 - k = (i.1 - (k + 1)) + 1 := by omega
      simp only [hik, hik1, ↓reduceDIte]
      have hidx : Fin.cast hn.symm ⟨i.1 - k, by omega⟩ =
          (Fin.cast (by omega : M - (k + 1) = n) ⟨i.1 - (k + 1), by omega⟩).succ := Fin.ext hsub
      rw [hidx, Fin.cons_succ]

private def suffixDecisionSet {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (snr : ℝ)
    {k : ℕ} (hk : k ≤ M) (w : Fin k → ℝ) : Set (Fin (M - k) → ℝ) :=
  {u | ∀ (j : Fin M), k ≤ j.1 →
    if hj : j.1 = 0 then
      -√(2 * snr) < appendPrefix hk w u j
    else
      appendPrefix hk w u j ∈ Set.Ioo
        (stdNormalLowerBound R snr j (Nat.pos_of_ne_zero hj)
          (fun idx : Fin j.1 ↦ appendPrefix hk w u ⟨idx.1, Nat.lt_trans idx.2 j.2⟩))
        (stdNormalUpperBound R snr j (Nat.pos_of_ne_zero hj)
          (fun idx : Fin j.1 ↦ appendPrefix hk w u ⟨idx.1, Nat.lt_trans idx.2 j.2⟩))}

private lemma measurable_appendPrefix_eval {M k : ℕ} (hk : k ≤ M) (w : Fin k → ℝ) (j : Fin M) :
    Measurable (fun u : Fin (M - k) → ℝ ↦ appendPrefix hk w u j) := by
  by_cases hj : j.1 < k
  · simp only [appendPrefix, hj, ↓reduceDIte]
    exact measurable_const
  · simp only [appendPrefix, hj, ↓reduceDIte]
    exact measurable_pi_apply _

private lemma measurableSet_suffixDecisionSet {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (snr : ℝ)
    {k : ℕ} (hk : k ≤ M) (w : Fin k → ℝ) :
    MeasurableSet (suffixDecisionSet R snr hk w) := by
  have h_eq : suffixDecisionSet R snr hk w =
      ⋂ (j : Fin M) (_ : k ≤ j.1),
        if hj : j.1 = 0 then
          {u | -√(2 * snr) < appendPrefix hk w u j}
        else
          {u | stdNormalLowerBound R snr j (Nat.pos_of_ne_zero hj)
              (fun idx : Fin j.1 ↦ appendPrefix hk w u ⟨idx.1, Nat.lt_trans idx.2 j.2⟩) <
              appendPrefix hk w u j} ∩
          {u | appendPrefix hk w u j <
              stdNormalUpperBound R snr j (Nat.pos_of_ne_zero hj)
              (fun idx : Fin j.1 ↦ appendPrefix hk w u ⟨idx.1, Nat.lt_trans idx.2 j.2⟩)} := by
    ext u
    simp only [suffixDecisionSet, Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall₂_congr fun j _ ↦ ?_
    split_ifs <;> rfl
  rw [h_eq]
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
  split_ifs with hj
  · exact measurableSet_lt measurable_const (measurable_appendPrefix_eval hk w j)
  · have h_lb_meas : Measurable (fun u : Fin (M - k) → ℝ ↦
        stdNormalLowerBound R snr j (Nat.pos_of_ne_zero hj)
          (fun idx : Fin j.1 ↦ appendPrefix hk w u ⟨idx.1, Nat.lt_trans idx.2 j.2⟩)) := by
      change Measurable (fun u : Fin (M - k) → ℝ ↦
        (1 / R j j) * (-(1 + R ⟨0, Fin.pos j⟩ j) *
          (appendPrefix hk w u ⟨0, Nat.lt_trans (Nat.pos_of_ne_zero hj) j.2⟩ + √(2 * snr)) -
          ∑ idx ∈ Finset.univ.filter (fun idx : Fin j.1 ↦ idx.1 ≠ 0),
            R ⟨idx.1, Nat.lt_trans idx.2 j.2⟩ j *
              appendPrefix hk w u ⟨idx.1, Nat.lt_trans idx.2 j.2⟩))
      refine measurable_const.mul (Measurable.sub ?_ ?_)
      · exact measurable_const.mul
          ((measurable_appendPrefix_eval hk w ⟨0, Nat.lt_trans (Nat.pos_of_ne_zero hj) j.2⟩).add
            measurable_const)
      · exact Finset.measurable_sum _ fun idx _ ↦
          measurable_const.mul (measurable_appendPrefix_eval hk w ⟨idx.1, Nat.lt_trans idx.2 j.2⟩)
    have h_ub_meas : Measurable (fun u : Fin (M - k) → ℝ ↦
        stdNormalUpperBound R snr j (Nat.pos_of_ne_zero hj)
          (fun idx : Fin j.1 ↦ appendPrefix hk w u ⟨idx.1, Nat.lt_trans idx.2 j.2⟩)) := by
      change Measurable (fun u : Fin (M - k) → ℝ ↦
        (1 / R j j) * ((1 - R ⟨0, Fin.pos j⟩ j) *
          (appendPrefix hk w u ⟨0, Nat.lt_trans (Nat.pos_of_ne_zero hj) j.2⟩ + √(2 * snr)) -
          ∑ idx ∈ Finset.univ.filter (fun idx : Fin j.1 ↦ idx.1 ≠ 0),
            R ⟨idx.1, Nat.lt_trans idx.2 j.2⟩ j *
              appendPrefix hk w u ⟨idx.1, Nat.lt_trans idx.2 j.2⟩))
      refine measurable_const.mul (Measurable.sub ?_ ?_)
      · exact measurable_const.mul
          ((measurable_appendPrefix_eval hk w ⟨0, Nat.lt_trans (Nat.pos_of_ne_zero hj) j.2⟩).add
            measurable_const)
      · exact Finset.measurable_sum _ fun idx _ ↦
          measurable_const.mul (measurable_appendPrefix_eval hk w ⟨idx.1, Nat.lt_trans idx.2 j.2⟩)
    exact (measurableSet_lt h_lb_meas (measurable_appendPrefix_eval hk w j)).inter
      (measurableSet_lt (measurable_appendPrefix_eval hk w j) h_ub_meas)

private lemma mem_suffixDecisionSet_cons_iff {M k : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (snr : ℝ)
    (hk_lt : k < M) (w : Fin k → ℝ) {n : ℕ} (hn : n + 1 = M - k) (a : ℝ) (u' : Fin n → ℝ) :
    ((Fin.cons a u') ∘ (finCongr hn).symm) ∈ suffixDecisionSet R snr hk_lt.le w ↔
      (if hk0 : k = 0 then
        a ∈ Set.Ioi (-√(2 * snr))
      else
        a ∈ Set.Ioo
          (stdNormalLowerBound R snr ⟨k, hk_lt⟩ (Nat.pos_of_ne_zero hk0) w)
          (stdNormalUpperBound R snr ⟨k, hk_lt⟩ (Nat.pos_of_ne_zero hk0) w)) ∧
      (u' ∘ (finCongr (by omega : n = M - (k + 1))).symm) ∈
        suffixDecisionSet R snr hk_lt (Fin.snoc w a) := by
  let u := (Fin.cons a u') ∘ (finCongr hn).symm
  let u_tail := u' ∘ (finCongr (by omega : n = M - (k + 1))).symm
  have h_app : appendPrefix hk_lt.le w u = appendPrefix hk_lt (Fin.snoc w a) u_tail :=
    appendPrefix_cons_eq_snoc hk_lt w hn a u'
  have h_uk : appendPrefix hk_lt.le w u ⟨k, hk_lt⟩ = a := by
    have hk_not_lt : ¬ (k < k) := lt_irrefl k
    have hidx0 : Fin.cast hn.symm ⟨k - k, by omega⟩ = 0 := Fin.ext (Nat.sub_self k)
    simp only [u, appendPrefix, Function.comp_apply, finCongr_symm_apply, hk_not_lt, ↓reduceDIte]
    rw [hidx0, Fin.cons_zero]
  have h_prefix : (fun idx : Fin k ↦ appendPrefix hk_lt.le w u ⟨idx.1, Nat.lt_trans idx.2 hk_lt⟩) =
      w := by
    ext idx
    simp [appendPrefix, idx.2]
  constructor
  · intro hu
    refine ⟨?_, ?_⟩
    · have hk_cond := hu ⟨k, hk_lt⟩ (le_refl k)
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceDIte, Set.mem_Ioi] at hk_cond ⊢
        rwa [← h_uk]
      · simp only [hk0, ↓reduceDIte] at hk_cond ⊢
        change appendPrefix hk_lt.le w u ⟨k, hk_lt⟩ ∈ Set.Ioo
          (stdNormalLowerBound R snr ⟨k, hk_lt⟩ (Nat.pos_of_ne_zero hk0)
            (fun idx : Fin k ↦ appendPrefix hk_lt.le w u ⟨idx.1, Nat.lt_trans idx.2 hk_lt⟩))
          (stdNormalUpperBound R snr ⟨k, hk_lt⟩ (Nat.pos_of_ne_zero hk0)
            (fun idx : Fin k ↦ appendPrefix hk_lt.le w u ⟨idx.1, Nat.lt_trans idx.2 hk_lt⟩))
          at hk_cond
        rwa [h_uk, h_prefix] at hk_cond
    · intro j hj
      have hj' := hu j (Nat.le_of_succ_le hj)
      by_cases hj0 : j.1 = 0
      · omega
      · simp only [hj0, ↓reduceDIte] at hj' ⊢
        change appendPrefix hk_lt.le w u j ∈ Set.Ioo
          (stdNormalLowerBound R snr j (Nat.pos_of_ne_zero hj0)
            (fun idx : Fin j.1 ↦ appendPrefix hk_lt.le w u ⟨idx.1, Nat.lt_trans idx.2 j.2⟩))
          (stdNormalUpperBound R snr j (Nat.pos_of_ne_zero hj0)
            (fun idx : Fin j.1 ↦ appendPrefix hk_lt.le w u ⟨idx.1, Nat.lt_trans idx.2 j.2⟩)) at hj'
        change appendPrefix hk_lt (Fin.snoc w a) u_tail j ∈ Set.Ioo
          (stdNormalLowerBound R snr j (Nat.pos_of_ne_zero hj0)
            (fun idx : Fin j.1 ↦
              appendPrefix hk_lt (Fin.snoc w a) u_tail ⟨idx.1, Nat.lt_trans idx.2 j.2⟩))
          (stdNormalUpperBound R snr j (Nat.pos_of_ne_zero hj0)
            (fun idx : Fin j.1 ↦
              appendPrefix hk_lt (Fin.snoc w a) u_tail ⟨idx.1, Nat.lt_trans idx.2 j.2⟩))
        rwa [← h_app]
  · rintro ⟨ha, hu'⟩ j hj
    by_cases hjk : j.1 = k
    · have hj_eq : j = ⟨k, hk_lt⟩ := Fin.ext hjk
      subst hj_eq
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceDIte, Set.mem_Ioi] at ha ⊢
        rwa [h_uk]
      · simp only [hk0, ↓reduceDIte] at ha ⊢
        change appendPrefix hk_lt.le w u ⟨k, hk_lt⟩ ∈ Set.Ioo
          (stdNormalLowerBound R snr ⟨k, hk_lt⟩ (Nat.pos_of_ne_zero hk0)
            (fun idx : Fin k ↦ appendPrefix hk_lt.le w u ⟨idx.1, Nat.lt_trans idx.2 hk_lt⟩))
          (stdNormalUpperBound R snr ⟨k, hk_lt⟩ (Nat.pos_of_ne_zero hk0)
            (fun idx : Fin k ↦ appendPrefix hk_lt.le w u ⟨idx.1, Nat.lt_trans idx.2 hk_lt⟩))
        rwa [h_uk, h_prefix]
    · have hk1j : k + 1 ≤ j.1 := by omega
      have hj0 : j.1 ≠ 0 := by omega
      have h_res := hu' j hk1j
      simp only [hj0, ↓reduceDIte] at h_res ⊢
      change appendPrefix hk_lt (Fin.snoc w a) u_tail j ∈ Set.Ioo
        (stdNormalLowerBound R snr j (Nat.pos_of_ne_zero hj0)
          (fun idx : Fin j.1 ↦
            appendPrefix hk_lt (Fin.snoc w a) u_tail ⟨idx.1, Nat.lt_trans idx.2 j.2⟩))
        (stdNormalUpperBound R snr j (Nat.pos_of_ne_zero hj0)
          (fun idx : Fin j.1 ↦
            appendPrefix hk_lt (Fin.snoc w a) u_tail ⟨idx.1, Nat.lt_trans idx.2 j.2⟩)) at h_res
      change appendPrefix hk_lt.le w u j ∈ Set.Ioo
        (stdNormalLowerBound R snr j (Nat.pos_of_ne_zero hj0)
          (fun idx : Fin j.1 ↦ appendPrefix hk_lt.le w u ⟨idx.1, Nat.lt_trans idx.2 j.2⟩))
        (stdNormalUpperBound R snr j (Nat.pos_of_ne_zero hj0)
          (fun idx : Fin j.1 ↦ appendPrefix hk_lt.le w u ⟨idx.1, Nat.lt_trans idx.2 j.2⟩))
      rwa [h_app]

private lemma integral_pi_suffixDecisionSet {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (snr : ℝ) :
    ∀ (m : ℕ) (k : ℕ) (hk : k ≤ M), M - k = m → ∀ (w : Fin k → ℝ),
      (Measure.pi fun _ : Fin (M - k) ↦ gaussianReal 0 1).real (suffixDecisionSet R snr hk w) =
        iteratedIntegralBiortho R snr k hk w := by
  intro m
  induction m with
  | zero =>
    intro k hk hm w
    have hkM : k = M := by omega
    subst hkM
    rw [iteratedIntegralBiortho_self]
    have h_univ : suffixDecisionSet R snr hk w = Set.univ := by
      ext u
      simp only [suffixDecisionSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro j hj
      exact False.elim (Nat.not_le.mpr j.2 hj)
    rw [h_univ, probReal_univ]
  | succ n ih =>
    intro k hk hm w
    have hk_lt : k < M := by omega
    have hn : n + 1 = M - k := hm.symm
    let ν : Measure ℝ := gaussianReal 0 1
    let e : Fin (n + 1) ≃ Fin (M - k) := finCongr hn
    let Φ := MeasurableEquiv.piCongrLeft (fun _ : Fin (M - k) ↦ ℝ) e
    have hmp : MeasurePreserving Φ (Measure.pi fun _ : Fin (n + 1) ↦ ν)
        (Measure.pi fun _ : Fin (M - k) ↦ ν) :=
      measurePreserving_piCongrLeft (fun _ : Fin (M - k) ↦ ν) e
    let S_pre : Set (Fin (n + 1) → ℝ) := Φ ⁻¹' suffixDecisionSet R snr hk w
    have hS_pre_meas : MeasurableSet S_pre :=
      (measurableSet_suffixDecisionSet R snr hk w).preimage Φ.measurable
    have h_real_eq : (Measure.pi fun _ : Fin (M - k) ↦ ν).real (suffixDecisionSet R snr hk w) =
        ∫ x : Fin (n + 1) → ℝ, S_pre.indicator 1 x
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ ν) := by
      rw [← hmp.map_eq, map_measureReal_apply Φ.measurable
        (measurableSet_suffixDecisionSet R snr hk w), ← integral_indicator_one hS_pre_meas]
    rw [h_real_eq]
    have hF_meas : Measurable (S_pre.indicator (1 : (Fin (n + 1) → ℝ) → ℝ)) :=
      measurable_const.indicator hS_pre_meas
    have hF_bound : ∀ x : Fin (n + 1) → ℝ,
        |S_pre.indicator 1 x| ≤ (1 : ℝ) := by
      intro x
      by_cases hx : x ∈ S_pre <;> simp [hx]
    have hF_int := MeasureTheory.Measure.integrable_comp_finCons_of_abs_le ν hF_meas hF_bound
    have hF_int' : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        S_pre.indicator (1 : (Fin (n + 1) → ℝ) → ℝ)
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p))
        (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) := by
      simpa only [fun p : ℝ × (Fin n → ℝ) ↦
        MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2] using hF_int
    rw [TauCeti.integral_pi_succ (fun _ : Fin (n + 1) ↦ ν), MeasureTheory.integral_prod _ hF_int']
    simp only [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
    let I_k : Set ℝ :=
      if hk0 : k = 0 then
        Set.Ioi (-√(2 * snr))
      else
        Set.Ioo
          (stdNormalLowerBound R snr ⟨k, hk_lt⟩ (Nat.pos_of_ne_zero hk0) w)
          (stdNormalUpperBound R snr ⟨k, hk_lt⟩ (Nat.pos_of_ne_zero hk0) w)
    have hI_k_meas : MeasurableSet I_k := by
      dsimp only [I_k]
      split_ifs
      · exact measurableSet_Ioi
      · exact measurableSet_Ioo
    let e_tail : Fin n ≃ Fin (M - (k + 1)) := finCongr (by omega : n = M - (k + 1))
    let Φ_tail := MeasurableEquiv.piCongrLeft (fun _ : Fin (M - (k + 1)) ↦ ℝ) e_tail
    have hmp_tail : MeasurePreserving Φ_tail (Measure.pi fun _ : Fin n ↦ ν)
        (Measure.pi fun _ : Fin (M - (k + 1)) ↦ ν) :=
      measurePreserving_piCongrLeft (fun _ : Fin (M - (k + 1)) ↦ ν) e_tail
    have h_inner_eq : ∀ a : ℝ,
        (∫ u' : Fin n → ℝ,
          S_pre.indicator (1 : (Fin (n + 1) → ℝ) → ℝ) (Fin.cons a u')
          ∂(Measure.pi fun _ : Fin n ↦ ν)) =
        I_k.indicator (1 : ℝ → ℝ) a *
          iteratedIntegralBiortho R snr (k + 1) hk_lt (Fin.snoc w a) := by
      intro a
      let S_tail_pre : Set (Fin n → ℝ) :=
        Φ_tail ⁻¹' suffixDecisionSet R snr hk_lt (Fin.snoc w a)
      have h_ind_factor : ∀ u' : Fin n → ℝ,
          S_pre.indicator (1 : (Fin (n + 1) → ℝ) → ℝ) (Fin.cons a u') =
            I_k.indicator (1 : ℝ → ℝ) a * S_tail_pre.indicator (1 : (Fin n → ℝ) → ℝ) u' := by
        intro u'
        have h_phi1 : Φ (Fin.cons a u') = (Fin.cons a u') ∘ (finCongr hn).symm := by
          ext j
          conv_lhs => rw [← e.apply_symm_apply j]
          exact MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ ↦ ℝ)
            (Fin.cons a u') (e.symm j)
        have h_phi2 : Φ_tail u' = u' ∘ (finCongr (by omega : n = M - (k + 1))).symm := by
          ext j
          conv_lhs => rw [← e_tail.apply_symm_apply j]
          exact MeasurableEquiv.piCongrLeft_apply_apply e_tail (β := fun _ ↦ ℝ)
            u' (e_tail.symm j)
        have h_mem_Ik : a ∈ I_k ↔
            (if hk0 : k = 0 then
              a ∈ Set.Ioi (-√(2 * snr))
            else
              a ∈ Set.Ioo
                (stdNormalLowerBound R snr ⟨k, hk_lt⟩ (Nat.pos_of_ne_zero hk0) w)
                (stdNormalUpperBound R snr ⟨k, hk_lt⟩ (Nat.pos_of_ne_zero hk0) w)) := by
          dsimp only [I_k]
          split_ifs <;> rfl
        have h_iff : Fin.cons a u' ∈ S_pre ↔ a ∈ I_k ∧ u' ∈ S_tail_pre := by
          change Φ (Fin.cons a u') ∈ suffixDecisionSet R snr hk w ↔
            a ∈ I_k ∧ Φ_tail u' ∈ suffixDecisionSet R snr hk_lt (Fin.snoc w a)
          rw [h_phi1, h_phi2, h_mem_Ik]
          exact mem_suffixDecisionSet_cons_iff R snr hk_lt w hn a u'
        by_cases ha : a ∈ I_k <;> by_cases hu' : u' ∈ S_tail_pre
        · simp [ha, hu', h_iff.mpr ⟨ha, hu'⟩]
        · simp [ha, hu', show Fin.cons a u' ∉ S_pre from fun h ↦ hu' (h_iff.mp h).2]
        · simp [ha, hu', show Fin.cons a u' ∉ S_pre from fun h ↦ ha (h_iff.mp h).1]
        · simp [ha, hu', show Fin.cons a u' ∉ S_pre from fun h ↦ ha (h_iff.mp h).1]
      simp_rw [h_ind_factor, integral_const_mul]
      congr 1
      have hS_tail_meas : MeasurableSet S_tail_pre :=
        (measurableSet_suffixDecisionSet R snr hk_lt (Fin.snoc w a)).preimage Φ_tail.measurable
      rw [integral_indicator_one hS_tail_meas,
        ← map_measureReal_apply Φ_tail.measurable
          (measurableSet_suffixDecisionSet R snr hk_lt (Fin.snoc w a)),
        hmp_tail.map_eq, ih (k + 1) hk_lt (by omega) (Fin.snoc w a)]
    have h_lhs_eq : (∫ a : ℝ,
        (∫ u' : Fin n → ℝ, S_pre.indicator 1 (Fin.cons a u') ∂(Measure.pi fun _ : Fin n ↦ ν))
        ∂ν) =
        ∫ a : ℝ, I_k.indicator (1 : ℝ → ℝ) a *
          iteratedIntegralBiortho R snr (k + 1) hk_lt (Fin.snoc w a) ∂(gaussianReal 0 1) :=
      integral_congr_ae (Filter.Eventually.of_forall h_inner_eq)
    rw [h_lhs_eq, integral_gaussianReal_eq_integral_smul one_ne_zero]
    have h_integrand : (fun a : ℝ ↦ gaussianPDFReal 0 1 a •
        (I_k.indicator (1 : ℝ → ℝ) a *
          iteratedIntegralBiortho R snr (k + 1) hk_lt (Fin.snoc w a))) =
        I_k.indicator (fun a : ℝ ↦
          stdNormalPDF a * iteratedIntegralBiortho R snr (k + 1) hk_lt (Fin.snoc w a)) := by
      ext a
      by_cases ha : a ∈ I_k <;> simp [ha, stdNormalPDF_def]
    rw [h_integrand, integral_indicator hI_k_meas]
    by_cases hk0 : k = 0
    · subst hk0
      rw [iteratedIntegralBiortho_zero R snr hk_lt w]
      have hI0 : I_k = Set.Ioi (-√(2 * snr)) := by simp [I_k]
      rw [hI0]
      refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
      have h_snoc0 : Fin.snoc w a = (fun _ : Fin (0 + 1) ↦ a) := by
        ext idx
        have hidx : idx = Fin.last 0 := Fin.ext (by omega)
        rw [hidx, Fin.snoc_last]
      rw [h_snoc0]
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      rw [iteratedIntegralBiortho_succ R snr hk_pos hk_lt w]
      have hIk : I_k = Set.Ioo
          (stdNormalLowerBound R snr ⟨k, hk_lt⟩ hk_pos w)
          (stdNormalUpperBound R snr ⟨k, hk_lt⟩ hk_pos w) := by simp [I_k, hk0]
      rw [hIk]

/-- Representation of the quasi-biorthogonal conditional correct-detection probability
$P_{c|+\mathbf{s}_i}$ as the $M$-fold iterated standard-normal integral with affine integration
bounds determined by the thin QR factor $\mathbf{R}$ of $\mathbf{S}_i$. -/
theorem quasiBiorthoCorrectProb_eq_iteratedIntegral {L M : ℕ} [NeZero M]
    {s : Fin M → EuclideanSpace ℝ (Fin L)} (hs : IsUnitLinearIndepCode s)
    {energy noisePSD : ℝ} (hE : 0 < energy) (hN : 0 < noisePSD) (i : Fin M) :
    quasiBiorthoCorrectProbPlus energy noisePSD s i =
      iteratedIntegralBiortho (qrFactorR s i) (energy / noisePSD) 0 (Nat.zero_le M) Fin.elim0 := by
  have hM : 0 < M := NeZero.pos M
  let q := qrBasis s i
  let R := qrFactorR s i
  let snr := energy / noisePSD
  have hq : Orthonormal ℝ q := qrBasis_orthonormal hs i
  have hq0 : q 0 = s i := qrBasis_zero_eq hs i
  have hU : R.IsUpperTriangular := qrFactorR_isUpperTriangular s i
  have h00 : ∀ h0 : 0 < M, R ⟨0, h0⟩ ⟨0, h0⟩ = 1 := fun _ ↦ qrFactorR_zero_zero hs i
  have hdiag : ∀ j : Fin M, 0 < R j j := qrFactorR_diag_pos hs i
  let σ : ℝ := √(noisePSD / 2)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by linarith)
  have hE_eq : √energy = σ * √(2 * snr) := by
    dsimp only [σ, snr]
    rw [← Real.sqrt_mul (by linarith)]
    congr 1
    field_simp [hN.ne']
  -- Step 1: Relate `x ∈ quasiBiorthoDecisionRegionPlus s i` to `y = Qᵀ x`
  let toY : EuclideanSpace ℝ (Fin L) → (Fin M → ℝ) := fun x k ↦ (orthoProjCLM q x).ofLp k
  let D_y : Set (Fin M → ℝ) := suffixDecisionSet R snr (Nat.zero_le M) Fin.elim0
  -- Wait: define `D_y` in y-coordinates first, then pull back along `stdMap`
  let Y_set : Set (Fin M → ℝ) :=
    {y | ∀ j : Fin M,
      if hj : j.1 = 0 then
        0 < y j
      else
        y j ∈ Set.Ioo
          (lowerBoundY R j (Nat.pos_of_ne_zero hj)
            (fun k : Fin j.1 ↦ y ⟨k.1, Nat.lt_trans k.2 j.2⟩))
          (upperBoundY R j (Nat.pos_of_ne_zero hj)
            (fun k : Fin j.1 ↦ y ⟨k.1, Nat.lt_trans k.2 j.2⟩))}
  have h_pre_toY : toY ⁻¹' Y_set = quasiBiorthoDecisionRegionPlus s i := by
    ext x
    simp only [Set.mem_preimage, Y_set, Set.mem_ofPred_eq, quasiBiorthoDecisionRegionPlus, toY,
      orthoProjCLM_apply]
    have h0_eq : (⟨0, hM⟩ : Fin M) = 0 := Fin.ext rfl
    have h_inner0 : ⟪s i, x⟫_ℝ = ⟪q ⟨0, hM⟩, x⟫_ℝ := by rw [h0_eq, hq0]
    have h_col0 : ⟪q ⟨0, hM⟩, x⟫_ℝ = ∑ k : Fin M, R k ⟨0, hM⟩ * ⟪q k, x⟫_ℝ := by
      rw [Finset.sum_eq_single ⟨0, hM⟩]
      · rw [h00 hM, one_mul]
      · intro k _ hk
        have hk_gt : (⟨0, hM⟩ : Fin M) < k :=
          Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk))
        rw [hU hk_gt, zero_mul]
      · intro h_abs
        exact False.elim (h_abs (Finset.mem_univ _))
    have h_shift_bij : Function.Bijective (cyclicShiftIdx M i) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨cyclicShiftIdx_injective i, rfl⟩
    constructor
    · intro hy
      refine ⟨?_, ?_⟩
      · have h0 := hy ⟨0, hM⟩
        simp only [↓reduceDIte] at h0
        rwa [h_inner0]
      · intro j hji
        obtain ⟨j', rfl⟩ := h_shift_bij.2 j
        have hj'0 : j' ≠ 0 := by
          intro h0
          rw [h0, cyclicShiftIdx_zero] at hji
          exact hji rfl
        have hj'_pos : 0 < j'.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj'0)
        have hj'_mem := hy j'
        simp only [hj'_pos.ne', ↓reduceDIte, Set.mem_Ioo] at hj'_mem
        have h_inner_j' : ⟪s (cyclicShiftIdx M i j'), x⟫_ℝ =
            ∑ k : Fin M, R k j' * ⟪q k, x⟫_ℝ := by
          change ⟪cyclicCodeVectors s i j', x⟫_ℝ = _
          rw [cyclicCodeVectors_eq_sum_qrBasis hs i j', sum_inner]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [real_inner_smul_left]
        have h_sub_pos : 0 < ∑ k : Fin M, (R k ⟨0, hM⟩ - R k j') * ⟪q k, x⟫_ℝ :=
          (inner_col_zero_sub_pos_iff hU h00 hj'_pos (hdiag j') (fun k ↦ ⟪q k, x⟫_ℝ)).mpr
            hj'_mem.2
        have h_add_pos : 0 < ∑ k : Fin M, (R k ⟨0, hM⟩ + R k j') * ⟪q k, x⟫_ℝ :=
          (inner_col_zero_add_pos_iff hU h00 hj'_pos (hdiag j') (fun k ↦ ⟪q k, x⟫_ℝ)).mpr
            hj'_mem.1
        rw [h_inner0, h_col0, h_inner_j', abs_lt]
        simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          at h_sub_pos h_add_pos
        constructor <;> linarith
    · rintro ⟨h_pos0, h_abs⟩ j'
      by_cases hj'0 : j'.1 = 0
      · have hj'_eq : j' = ⟨0, hM⟩ := Fin.ext hj'0
        simp only [↓reduceDIte, hj'_eq]
        rwa [← h_inner0]
      · have hj'_pos : 0 < j'.1 := Nat.pos_of_ne_zero hj'0
        have hj_ne : cyclicShiftIdx M i j' ≠ i := by
          intro heq
          have := cyclicShiftIdx_injective i (heq.trans (cyclicShiftIdx_zero i).symm)
          exact hj'0 (Fin.mk.inj_iff.mp this)
        have h_lt := h_abs (cyclicShiftIdx M i j') hj_ne
        have h_inner_j' : ⟪s (cyclicShiftIdx M i j'), x⟫_ℝ =
            ∑ k : Fin M, R k j' * ⟪q k, x⟫_ℝ := by
          change ⟪cyclicCodeVectors s i j', x⟫_ℝ = _
          rw [cyclicCodeVectors_eq_sum_qrBasis hs i j', sum_inner]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [real_inner_smul_left]
        rw [h_inner0, h_col0, h_inner_j', abs_lt] at h_lt
        have h_sub_pos : 0 < ∑ k : Fin M, (R k ⟨0, hM⟩ - R k j') * ⟪q k, x⟫_ℝ := by
          simp only [sub_mul, Finset.sum_sub_distrib]
          linarith [h_lt.2]
        have h_add_pos : 0 < ∑ k : Fin M, (R k ⟨0, hM⟩ + R k j') * ⟪q k, x⟫_ℝ := by
          simp only [add_mul, Finset.sum_add_distrib]
          linarith [h_lt.1]
        simp only [hj'0, ↓reduceDIte, Set.mem_Ioo]
        exact ⟨(inner_col_zero_add_pos_iff hU h00 hj'_pos (hdiag j') (fun k ↦ ⟪q k, x⟫_ℝ)).mp
            h_add_pos,
          (inner_col_zero_sub_pos_iff hU h00 hj'_pos (hdiag j') (fun k ↦ ⟪q k, x⟫_ℝ)).mp
            h_sub_pos⟩
  -- Step 2: Push forward AWGN measure along `toY` and relate to standardized `Measure.pi`
  let var : ℝ≥0 := ⟨noisePSD / 2, by linarith⟩
  have hvar_coe : (var : ℝ) = noisePSD / 2 := rfl
  let stdMap : (Fin M → ℝ) → (Fin M → ℝ) := fun v k ↦
    if k.1 = 0 then √energy + σ * v k else σ * v k
  have h_stdMap_meas : Measurable stdMap := by
    refine Measurable.of_eval fun k ↦ ?_
    by_cases hk : k.1 = 0 <;> simp only [stdMap, hk, ↓reduceIte] <;> fun_prop
  have h_pi_std : (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1).map stdMap =
      (awgnReceivedMeasure energy noisePSD (s i)).map toY := by
    have h_coord : ∀ k : Fin M,
        (gaussianReal 0 1).map (fun t : ℝ ↦ if k.1 = 0 then √energy + σ * t else σ * t) =
          gaussianReal ((orthoProjCLM q (√energy • s i)).ofLp k) var := by
      intro k
      have h_scale : (gaussianReal 0 1).map (σ * ·) = gaussianReal 0 var := by
        rw [gaussianReal_map_const_mul]
        congr 1
        · ring
        · ext
          change σ ^ 2 * 1 = noisePSD / 2
          rw [mul_one, Real.sq_sqrt (by linarith : 0 ≤ noisePSD / 2)]
      by_cases hk : k.1 = 0
      · have hk0 : k = 0 := Fin.ext hk
        have h_mean0 : (orthoProjCLM q (√energy • s i)).ofLp k = √energy := by
          rw [hk0, orthoProjCLM_apply, hq0, real_inner_smul_right, real_inner_self_eq_norm_sq,
            hs.1 i, one_pow, mul_one]
        have h_comp : (fun t : ℝ ↦ if k.1 = 0 then √energy + σ * t else σ * t) =
            (fun t : ℝ ↦ √energy + t) ∘ (fun t : ℝ ↦ σ * t) := by
          ext t
          simp [hk]
        rw [h_comp, ← Measure.map_map (by fun_prop) (by fun_prop), h_scale,
          gaussianReal_map_const_add, zero_add, h_mean0]
      · have h_meank : (orthoProjCLM q (√energy • s i)).ofLp k = 0 := by
          have hk_ne0 : k ≠ 0 := fun h ↦ hk (congrArg Fin.val h)
          simp [orthoProjCLM_apply, ← hq0, hq.2 hk_ne0]
        have h_fn : (fun t : ℝ ↦ if k.1 = 0 then √energy + σ * t else σ * t) = (σ * ·) := by
          ext t
          simp [hk]
        rw [h_fn, h_scale, h_meank]
    let coordMap : Fin M → ℝ → ℝ := fun k t ↦ if k.1 = 0 then √energy + σ * t else σ * t
    have h_coord_aem : ∀ k : Fin M, AEMeasurable (coordMap k) (gaussianReal 0 1) := by
      intro k
      refine Measurable.aemeasurable ?_
      by_cases hk : k.1 = 0
      · have h_eq : coordMap k = fun t ↦ √energy + σ * t := by
          ext t
          simp only [coordMap, hk, ↓reduceIte]
        rw [h_eq]
        fun_prop
      · have h_eq : coordMap k = fun t ↦ σ * t := by
          ext t
          simp only [coordMap, hk, ↓reduceIte]
        rw [h_eq]
        fun_prop
    have h_pi_map : (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1).map stdMap =
        Measure.pi fun k : Fin M ↦ gaussianReal ((orthoProjCLM q (√energy • s i)).ofLp k) var := by
      rw [show stdMap = (fun v k ↦ coordMap k (v k)) from rfl, Measure.pi_map_pi h_coord_aem]
      exact congrArg Measure.pi (funext h_coord)
    have h_awgn_map : (awgnReceivedMeasure energy noisePSD (s i)).map toY =
        Measure.pi fun k : Fin M ↦ gaussianReal ((orthoProjCLM q (√energy • s i)).ofLp k) var := by
      have h_comp : toY = WithLp.ofLp ∘ orthoProjCLM q := rfl
      have h_awgn_eq : awgnReceivedMeasure energy noisePSD (s i) =
          multivariateGaussian (√energy • s i) ((var : ℝ) • (1 : Matrix (Fin L) (Fin L) ℝ)) := rfl
      rw [h_comp, ← Measure.map_map (WithLp.measurable_ofLp 2 (Fin M → ℝ))
        (orthoProjCLM q).measurable, h_awgn_eq,
        orthoProjCLM_map_multivariateGaussian_eq_pi hq (√energy • s i) var,
        Measure.map_map (WithLp.measurable_ofLp 2 (Fin M → ℝ))
          (WithLp.measurable_toLp 2 (Fin M → ℝ))]
      have h_id : (WithLp.ofLp : EuclideanSpace ℝ (Fin M) → (Fin M → ℝ)) ∘
          (WithLp.toLp 2 : (Fin M → ℝ) → EuclideanSpace ℝ (Fin M)) = id := by
        ext x k
        rfl
      rw [h_id, Measure.map_id]
    rw [h_pi_map, h_awgn_map]
  -- Step 3: Pull back `Y_set` along `stdMap` to `D_y = suffixDecisionSet R snr 0 Fin.elim0`
  have h_pre_std : stdMap ⁻¹' Y_set = D_y := by
    ext v
    simp only [Set.mem_preimage, Y_set, D_y, suffixDecisionSet, Set.mem_ofPred_eq,
      appendPrefix_zero, Nat.zero_le, forall_true_left]
    refine forall_congr' fun j ↦ ?_
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceDIte, stdMap, ↓reduceIte, hE_eq]
      constructor
      · intro h
        nlinarith
      · intro h
        nlinarith
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj
      have h_lb := lowerBoundY_standardize (energy := energy) R hN hj_pos
        (fun k : Fin j.1 ↦ v ⟨k.1, Nat.lt_trans k.2 j.2⟩)
      have h_ub := upperBoundY_standardize (energy := energy) R hN hj_pos
        (fun k : Fin j.1 ↦ v ⟨k.1, Nat.lt_trans k.2 j.2⟩)
      have h_sub_eq : (fun k : Fin j.1 ↦ stdMap v ⟨k.1, Nat.lt_trans k.2 j.2⟩) =
          (fun k : Fin j.1 ↦
            if k.1 = 0 then √energy + σ * v ⟨k.1, Nat.lt_trans k.2 j.2⟩
            else σ * v ⟨k.1, Nat.lt_trans k.2 j.2⟩) := rfl
      simp only [hj, ↓reduceDIte, Set.mem_Ioo, stdMap]
      rw [h_sub_eq, h_lb, h_ub]
      change σ * stdNormalLowerBound R snr j hj_pos _ < σ * v j ∧
        σ * v j < σ * stdNormalUpperBound R snr j hj_pos _ ↔ _
      rw [mul_lt_mul_iff_right₀ hσ, mul_lt_mul_iff_right₀ hσ]
  have hY_meas : MeasurableSet Y_set := by
    have h_eq : Y_set =
        ⋂ (j : Fin M),
          if hj : j.1 = 0 then
            {y | 0 < y j}
          else
            {y | lowerBoundY R j (Nat.pos_of_ne_zero hj)
                (fun idx : Fin j.1 ↦ y ⟨idx.1, Nat.lt_trans idx.2 j.2⟩) < y j} ∩
            {y | y j < upperBoundY R j (Nat.pos_of_ne_zero hj)
                (fun idx : Fin j.1 ↦ y ⟨idx.1, Nat.lt_trans idx.2 j.2⟩)} := by
      ext y
      simp only [Y_set, Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun j ↦ ?_
      split_ifs <;> rfl
    rw [h_eq]
    refine MeasurableSet.iInter fun j ↦ ?_
    split_ifs with hj
    · exact measurableSet_lt measurable_const (measurable_pi_apply j)
    · have h_lb_meas : Measurable (fun y : Fin M → ℝ ↦
          lowerBoundY R j (Nat.pos_of_ne_zero hj)
            (fun idx : Fin j.1 ↦ y ⟨idx.1, Nat.lt_trans idx.2 j.2⟩)) := by
        change Measurable (fun y : Fin M → ℝ ↦
          (-y ⟨0, Nat.lt_trans (Nat.pos_of_ne_zero hj) j.2⟩ -
            ∑ idx : Fin j.1, R ⟨idx.1, Nat.lt_trans idx.2 j.2⟩ j *
              y ⟨idx.1, Nat.lt_trans idx.2 j.2⟩) / R j j)
        refine Measurable.div_const (Measurable.sub
          (measurable_pi_apply (⟨0, Nat.lt_trans (Nat.pos_of_ne_zero hj) j.2⟩ : Fin M)).neg ?_) _
        exact Finset.measurable_sum _ fun idx _ ↦
          measurable_const.mul
            (measurable_pi_apply (⟨idx.1, Nat.lt_trans idx.2 j.2⟩ : Fin M))
      have h_ub_meas : Measurable (fun y : Fin M → ℝ ↦
          upperBoundY R j (Nat.pos_of_ne_zero hj)
            (fun idx : Fin j.1 ↦ y ⟨idx.1, Nat.lt_trans idx.2 j.2⟩)) := by
        change Measurable (fun y : Fin M → ℝ ↦
          (y ⟨0, Nat.lt_trans (Nat.pos_of_ne_zero hj) j.2⟩ -
            ∑ idx : Fin j.1, R ⟨idx.1, Nat.lt_trans idx.2 j.2⟩ j *
              y ⟨idx.1, Nat.lt_trans idx.2 j.2⟩) / R j j)
        refine Measurable.div_const (Measurable.sub
          (measurable_pi_apply (⟨0, Nat.lt_trans (Nat.pos_of_ne_zero hj) j.2⟩ : Fin M)) ?_) _
        exact Finset.measurable_sum _ fun idx _ ↦
          measurable_const.mul
            (measurable_pi_apply (⟨idx.1, Nat.lt_trans idx.2 j.2⟩ : Fin M))
      exact (measurableSet_lt h_lb_meas (measurable_pi_apply j)).inter
        (measurableSet_lt (measurable_pi_apply j) h_ub_meas)
  have h_toY_meas : Measurable toY :=
    (WithLp.measurable_ofLp 2 (Fin M → ℝ)).comp (orthoProjCLM q).measurable
  -- Step 4: Combine measure pushforwards and apply `integral_pi_suffixDecisionSet`
  calc quasiBiorthoCorrectProbPlus energy noisePSD s i
      = (awgnReceivedMeasure energy noisePSD (s i)).real (toY ⁻¹' Y_set) := by
        rw [quasiBiorthoCorrectProbPlus, h_pre_toY]
    _ = ((awgnReceivedMeasure energy noisePSD (s i)).map toY).real Y_set :=
        (map_measureReal_apply h_toY_meas hY_meas).symm
    _ = ((Measure.pi fun _ : Fin M ↦ gaussianReal 0 1).map stdMap).real Y_set := by
        rw [h_pi_std]
    _ = (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1).real D_y := by
        rw [map_measureReal_apply h_stdMap_meas hY_meas, h_pre_std]
    _ = iteratedIntegralBiortho R snr 0 (Nat.zero_le M) Fin.elim0 :=
        integral_pi_suffixDecisionSet R snr M 0 (Nat.zero_le M) (Nat.sub_zero M) Fin.elim0

/-! ### Biorthogonal specialization -/

private lemma qrFactorR_eq_one_of_orthonormal {L M : ℕ}
    {s : Fin M → EuclideanSpace ℝ (Fin L)} (hs : Orthonormal ℝ s) (i : Fin M) :
    qrFactorR s i = 1 := by
  let v := cyclicCodeVectors s i
  have hv_orth : Orthonormal ℝ v := by
    refine ⟨fun j ↦ hs.1 (cyclicShiftIdx M i j), fun a b hab ↦ ?_⟩
    exact hs.2 fun h ↦ hab (cyclicShiftIdx_injective i h)
  have hgs : InnerProductSpace.gramSchmidt ℝ v = v :=
    InnerProductSpace.gramSchmidt_of_orthogonal ℝ hv_orth.2
  have hqb : ∀ j : Fin M, qrBasis s i j = v j := by
    intro j
    change (‖InnerProductSpace.gramSchmidt ℝ v j‖ : ℝ)⁻¹ • InnerProductSpace.gramSchmidt ℝ v j = v j
    rw [hgs, hv_orth.1 j]
    simp
  ext k j
  change ⟪qrBasis s i k, v j⟫_ℝ = (1 : Matrix (Fin M) (Fin M) ℝ) k j
  rw [hqb k, Matrix.one_apply]
  split_ifs with hkj
  · subst hkj
    rw [real_inner_self_eq_norm_sq, hv_orth.1 k, one_pow]
  · exact hv_orth.2 hkj

private lemma stdNormalUpperBound_one {M : ℕ} (snr : ℝ) (j : Fin M) (hj : 0 < j.1)
    (v : Fin j.1 → ℝ) :
    stdNormalUpperBound (1 : Matrix (Fin M) (Fin M) ℝ) snr j hj v = v ⟨0, hj⟩ + √(2 * snr) := by
  have h0j : (⟨0, Fin.pos j⟩ : Fin M) ≠ j := fun h ↦ hj.ne (congrArg Fin.val h)
  have h_sum : ∑ k ∈ Finset.univ.filter (fun k : Fin j.1 ↦ k.1 ≠ 0),
      (1 : Matrix (Fin M) (Fin M) ℝ) ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * v k = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hkj : (⟨k.1, Nat.lt_trans k.2 j.2⟩ : Fin M) ≠ j :=
      fun h ↦ k.2.ne (congrArg Fin.val h)
    simp [hkj]
  change (1 / (1 : Matrix (Fin M) (Fin M) ℝ) j j) *
    ((1 - (1 : Matrix (Fin M) (Fin M) ℝ) ⟨0, Fin.pos j⟩ j) * (v ⟨0, hj⟩ + √(2 * snr)) -
      ∑ k ∈ Finset.univ.filter (fun k : Fin j.1 ↦ k.1 ≠ 0),
        (1 : Matrix (Fin M) (Fin M) ℝ) ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * v k) = _
  rw [h_sum]
  simp [h0j]

private lemma stdNormalLowerBound_one {M : ℕ} (snr : ℝ) (j : Fin M) (hj : 0 < j.1)
    (v : Fin j.1 → ℝ) :
    stdNormalLowerBound (1 : Matrix (Fin M) (Fin M) ℝ) snr j hj v = -v ⟨0, hj⟩ - √(2 * snr) := by
  have h0j : (⟨0, Fin.pos j⟩ : Fin M) ≠ j := fun h ↦ hj.ne (congrArg Fin.val h)
  have h_sum : ∑ k ∈ Finset.univ.filter (fun k : Fin j.1 ↦ k.1 ≠ 0),
      (1 : Matrix (Fin M) (Fin M) ℝ) ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * v k = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hkj : (⟨k.1, Nat.lt_trans k.2 j.2⟩ : Fin M) ≠ j :=
      fun h ↦ k.2.ne (congrArg Fin.val h)
    simp [hkj]
  change (1 / (1 : Matrix (Fin M) (Fin M) ℝ) j j) *
    (-(1 + (1 : Matrix (Fin M) (Fin M) ℝ) ⟨0, Fin.pos j⟩ j) * (v ⟨0, hj⟩ + √(2 * snr)) -
      ∑ k ∈ Finset.univ.filter (fun k : Fin j.1 ↦ k.1 ≠ 0),
        (1 : Matrix (Fin M) (Fin M) ℝ) ⟨k.1, Nat.lt_trans k.2 j.2⟩ j * v k) = _
  rw [h_sum]
  simp only [Matrix.one_apply, ↓reduceIte, h0j]
  ring

private lemma iteratedIntegralBiortho_one_tail {M : ℕ} (snr : ℝ) :
    ∀ (m : ℕ) (k : ℕ) (hk_pos : 0 < k) (hk : k ≤ M), M - k = m → ∀ (v : Fin k → ℝ),
      -√(2 * snr) < v ⟨0, hk_pos⟩ →
      iteratedIntegralBiortho (1 : Matrix (Fin M) (Fin M) ℝ) snr k hk v =
        (stdNormalCDF (v ⟨0, hk_pos⟩ + √(2 * snr)) -
          stdNormalCDF (-v ⟨0, hk_pos⟩ - √(2 * snr))) ^ (M - k) := by
  intro m
  induction m with
  | zero =>
    intro k _ hk hm _ _
    have hkM : k = M := by omega
    subst hkM
    rw [iteratedIntegralBiortho_self, Nat.sub_self, pow_zero]
  | succ n ih =>
    intro k hk_pos hk hm v hv0
    have hk_lt : k < M := by omega
    rw [iteratedIntegralBiortho_succ _ _ hk_pos hk_lt v,
      stdNormalLowerBound_one, stdNormalUpperBound_one]
    have h_inner : ∀ vk : ℝ,
        iteratedIntegralBiortho (1 : Matrix (Fin M) (Fin M) ℝ) snr (k + 1) hk_lt (Fin.snoc v vk) =
          (stdNormalCDF (v ⟨0, hk_pos⟩ + √(2 * snr)) -
            stdNormalCDF (-v ⟨0, hk_pos⟩ - √(2 * snr))) ^ (M - (k + 1)) := by
      intro vk
      have h0 : (Fin.snoc (α := fun _ : Fin (k + 1) ↦ ℝ) v vk) ⟨0, Nat.succ_pos k⟩ =
          v ⟨0, hk_pos⟩ := by
        have hidx : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = (⟨0, hk_pos⟩ : Fin k).castSucc :=
          Fin.ext rfl
        rw [hidx]
        exact Fin.snoc_castSucc (α := fun _ : Fin (k + 1) ↦ ℝ) vk v ⟨0, hk_pos⟩
      rw [ih (k + 1) (Nat.succ_pos k) hk_lt (by omega) (Fin.snoc v vk) (by rwa [h0]), h0]
    simp_rw [h_inner, integral_mul_const]
    let a := -v ⟨0, hk_pos⟩ - √(2 * snr)
    let b := v ⟨0, hk_pos⟩ + √(2 * snr)
    have hab : a ≤ b := by
      dsimp only [a, b]
      linarith
    have h_int_ab : ∫ vk in Set.Ioo a b, stdNormalPDF vk = stdNormalCDF b - stdNormalCDF a := by
      rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hab, intervalIntegral_stdNormalPDF]
    rw [h_int_ab, ← pow_succ', show M - (k + 1) + 1 = M - k by omega]

/-- Biorthogonal specialization of $P_{c|+\mathbf{s}_i}$ when
$\{\mathbf{s}_0, \dots, \mathbf{s}_{M-1}\}$ is an orthonormal family:
$P_{c|+\mathbf{s}_i} = \int_{-\sqrt{2\mathcal{E}/N_0}}^{\infty} f(v_0)
\left[\Phi\!\left(v_0 + \sqrt{\frac{2\mathcal{E}}{N_0}}\right) -
\Phi\!\left(-v_0 - \sqrt{\frac{2\mathcal{E}}{N_0}}\right)\right]^{M-1} dv_0$. -/
theorem quasiBiorthoCorrectProb_orth {L M : ℕ} [NeZero M]
    {s : Fin M → EuclideanSpace ℝ (Fin L)} (hs : Orthonormal ℝ s)
    {energy noisePSD : ℝ} (hE : 0 < energy) (hN : 0 < noisePSD) (i : Fin M) :
    quasiBiorthoCorrectProbPlus energy noisePSD s i =
      ∫ v₀ in Set.Ioi (-√(2 * (energy / noisePSD))),
        stdNormalPDF v₀ *
          (stdNormalCDF (v₀ + √(2 * (energy / noisePSD))) -
            stdNormalCDF (-v₀ - √(2 * (energy / noisePSD)))) ^ (M - 1) := by
  have hM : 0 < M := NeZero.pos M
  have h_code : IsUnitLinearIndepCode s := ⟨hs.1, hs.linearIndependent⟩
  rw [quasiBiorthoCorrectProb_eq_iteratedIntegral h_code hE hN i,
    qrFactorR_eq_one_of_orthonormal hs i, iteratedIntegralBiortho_zero _ _ hM Fin.elim0]
  refine setIntegral_congr_fun measurableSet_Ioi fun v₀ hv₀ ↦ ?_
  rw [iteratedIntegralBiortho_one_tail (energy / noisePSD) (M - 1) 1 Nat.one_pos hM rfl
    (fun _ ↦ v₀) hv₀]

/-- Biorthogonal specialization of the average symbol error probability $P_e$ when
$\{\mathbf{s}_0, \dots, \mathbf{s}_{M-1}\}$ is an orthonormal family. -/
theorem quasiBiorthoErrorProb_orth {L M : ℕ} [NeZero M]
    {s : Fin M → EuclideanSpace ℝ (Fin L)} (hs : Orthonormal ℝ s)
    {energy noisePSD : ℝ} (hE : 0 < energy) (hN : 0 < noisePSD) :
    quasiBiorthoErrorProb energy noisePSD s =
      1 - ∫ v₀ in Set.Ioi (-√(2 * (energy / noisePSD))),
        stdNormalPDF v₀ *
          (stdNormalCDF (v₀ + √(2 * (energy / noisePSD))) -
            stdNormalCDF (-v₀ - √(2 * (energy / noisePSD)))) ^ (M - 1) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [quasiBiorthoErrorProb_eq_one_sub_avg]
  simp_rw [quasiBiorthoCorrectProb_orth hs hE hN]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hM_ne]

/-! ### Monte Carlo integration and Chebyshev sample complexity -/

/-- Product sample space $(\mathbb{R}^M)^{M \times K}$ for drawing $K$ independent
standard-normal $M$-vectors per symbol index $i \in \{0, \dots, M-1\}$. -/
abbrev mcSampleSpace (M K : ℕ) :=
  Fin M → Fin K → EuclideanSpace ℝ (Fin M)

/-- Product probability measure on `mcSampleSpace M K` under which all $K M$ samples are
i.i.d. $\mathcal{N}(\mathbf{0}, \mathbf{I}_M)$. -/
noncomputable def mcSampleMeasure (M K : ℕ) : Measure (mcSampleSpace M K) :=
  Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin K ↦
    multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)

instance instIsProbabilityMeasureMcSampleMeasure (M K : ℕ) :
    IsProbabilityMeasure (mcSampleMeasure M K) := by
  unfold mcSampleMeasure
  infer_instance

/-- Decision-region indicator $g_i(\mathbf{v}) = \mathbf{1}_{D_i}(\mathbf{v})$ for the
$i$-th integration domain $D_i \subseteq \mathbb{R}^M$. -/
noncomputable def mcIndicator {M : ℕ} (D : Fin M → Set (EuclideanSpace ℝ (Fin M)))
    (i : Fin M) (v : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (D i).indicator 1 v

/-- Monte Carlo estimator $G_i = \frac{1}{K}\sum_{k=0}^{K-1} g_i(\mathbf{V}_{i,k})$ for the
$i$-th conditional correct-detection probability $P_{c|\mathbf{s}_i}$. -/
noncomputable def mcSymbolEstimator {M K : ℕ} (D : Fin M → Set (EuclideanSpace ℝ (Fin M)))
    (i : Fin M) (ω : mcSampleSpace M K) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, mcIndicator D i (ω i k)

/-- Overall Monte Carlo estimator $G = \frac{1}{M}\sum_{i=0}^{M-1} G_i$ for the average
correct-detection probability $P_c = 1 - P_e$. -/
noncomputable def mcEstimator {M K : ℕ} (D : Fin M → Set (EuclideanSpace ℝ (Fin M)))
    (ω : mcSampleSpace M K) : ℝ :=
  (1 / (M : ℝ)) * ∑ i : Fin M, mcSymbolEstimator D i ω

private lemma measurable_mcIndicator {M : ℕ} {D : Fin M → Set (EuclideanSpace ℝ (Fin M))}
    {i : Fin M} (hD : MeasurableSet (D i)) :
    Measurable (mcIndicator D i) :=
  measurable_const.indicator hD

private lemma memLp_mcIndicator {M : ℕ} {D : Fin M → Set (EuclideanSpace ℝ (Fin M))}
    {i : Fin M} (hD : MeasurableSet (D i)) :
    MemLp (mcIndicator D i) 2 (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)) := by
  refine memLp_of_bounded (a := 0) (b := 1) (ae_of_all _ fun v ↦ ?_)
    (measurable_mcIndicator hD).aestronglyMeasurable 2
  by_cases hv : v ∈ D i <;> simp [mcIndicator, hv]

private lemma measurable_mcSymbolEstimator {M K : ℕ}
    {D : Fin M → Set (EuclideanSpace ℝ (Fin M))} {i : Fin M} (hD : MeasurableSet (D i)) :
    Measurable (fun x : Fin K → EuclideanSpace ℝ (Fin M) ↦
      (1 / (K : ℝ)) * ∑ k : Fin K, mcIndicator D i (x k)) :=
  measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    (measurable_mcIndicator hD).comp (measurable_pi_apply k))

private lemma memLp_mcSymbolEstimator_slice {M K : ℕ}
    {D : Fin M → Set (EuclideanSpace ℝ (Fin M))} {i : Fin M} (hD : MeasurableSet (D i)) :
    MemLp (fun x : Fin K → EuclideanSpace ℝ (Fin M) ↦
      (1 / (K : ℝ)) * ∑ k : Fin K, mcIndicator D i (x k)) 2
      (Measure.pi fun _ : Fin K ↦ multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)) := by
  refine memLp_of_bounded (a := 0) (b := 1) (ae_of_all _ fun x ↦ ?_)
    (measurable_mcSymbolEstimator (K := K) hD).aestronglyMeasurable 2
  rw [Set.mem_Icc]
  have h_sum_nonneg : 0 ≤ ∑ k : Fin K, mcIndicator D i (x k) :=
    Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have h_sum_le : ∑ k : Fin K, mcIndicator D i (x k) ≤ (K : ℝ) := by
    calc ∑ k : Fin K, mcIndicator D i (x k)
        ≤ ∑ _k : Fin K, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          by_cases hk : x k ∈ D i <;> simp [mcIndicator, hk]
      _ = (K : ℝ) := by simp
  constructor
  · nlinarith [show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity]
  · by_cases hK : K = 0
    · simp [hK]
    · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
      calc (1 / (K : ℝ)) * ∑ k : Fin K, mcIndicator D i (x k)
          ≤ (1 / (K : ℝ)) * (K : ℝ) := by gcongr
        _ = 1 := one_div_mul_cancel hK_pos.ne'

private lemma memLp_mcEstimator {M K : ℕ}
    {D : Fin M → Set (EuclideanSpace ℝ (Fin M))} (hD : ∀ i, MeasurableSet (D i)) :
    MemLp (mcEstimator (K := K) D) 2 (mcSampleMeasure M K) := by
  have h_meas : Measurable (mcEstimator (K := K) D) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_mcSymbolEstimator (K := K) (hD i)).comp (measurable_pi_apply i))
  refine memLp_of_bounded (a := 0) (b := 1) (ae_of_all _ fun ω ↦ ?_) h_meas.aestronglyMeasurable 2
  rw [Set.mem_Icc]
  have h_sym_nonneg : ∀ i : Fin M, 0 ≤ mcSymbolEstimator (K := K) D i ω := fun i ↦
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have h_sym_le : ∀ i : Fin M, mcSymbolEstimator (K := K) D i ω ≤ 1 := by
    intro i
    by_cases hK : K = 0
    · simp [mcSymbolEstimator, hK]
    · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
      have h_sum_le : ∑ k : Fin K, mcIndicator D i (ω i k) ≤ (K : ℝ) := by
        calc ∑ k : Fin K, mcIndicator D i (ω i k)
            ≤ ∑ _k : Fin K, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
              by_cases hk : ω i k ∈ D i <;> simp [mcIndicator, hk]
          _ = (K : ℝ) := by simp
      calc mcSymbolEstimator (K := K) D i ω
          = (1 / (K : ℝ)) * ∑ k : Fin K, mcIndicator D i (ω i k) := rfl
        _ ≤ (1 / (K : ℝ)) * (K : ℝ) := by gcongr
        _ = 1 := one_div_mul_cancel hK_pos.ne'
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ h_sym_nonneg i)
  · by_cases hM : M = 0
    · simp [mcEstimator, hM]
    · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
      calc mcEstimator (K := K) D ω
          = (1 / (M : ℝ)) * ∑ i : Fin M, mcSymbolEstimator (K := K) D i ω := rfl
        _ ≤ (1 / (M : ℝ)) * ∑ _i : Fin M, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h_sym_le i) (by positivity)
        _ = (1 / (M : ℝ)) * (M : ℝ) := by simp
        _ = 1 := one_div_mul_cancel hM_pos.ne'

/-- Expectation of the indicator $g_i(\mathbf{V})$ under $\mathcal{N}(\mathbf{0}, \mathbf{I}_M)$
equals the Gaussian probability $\mathbb{P}(\mathbf{V} \in D_i)$. -/
theorem integral_mcIndicator {M : ℕ} {D : Fin M → Set (EuclideanSpace ℝ (Fin M))}
    {i : Fin M} (hD : MeasurableSet (D i)) :
    ∫ v, mcIndicator D i v ∂(multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)) =
      (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)).real (D i) :=
  integral_indicator_one hD

/-- Unbiasedness of the per-symbol Monte Carlo estimator $G_i$:
$\mathbb{E}[G_i] = \mathbb{P}(\mathbf{V} \in D_i)$. -/
theorem integral_mcSymbolEstimator {M K : ℕ} (hK : 0 < K)
    {D : Fin M → Set (EuclideanSpace ℝ (Fin M))} {i : Fin M} (hD : MeasurableSet (D i)) :
    ∫ ω, mcSymbolEstimator D i ω ∂(mcSampleMeasure M K) =
      (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)).real (D i) := by
  let ν := multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)
  let πK := Measure.pi fun _ : Fin K ↦ ν
  have h_eval_i : MeasurePreserving (Function.eval i) (mcSampleMeasure M K) πK :=
    measurePreserving_eval _ i
  have h_int_πK : ∫ x : Fin K → EuclideanSpace ℝ (Fin M),
      (1 / (K : ℝ)) * ∑ k : Fin K, mcIndicator D i (x k) ∂πK = ν.real (D i) := by
    have h_int_k : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        Integrable (fun x : Fin K → EuclideanSpace ℝ (Fin M) ↦ mcIndicator D i (x k)) πK :=
      fun k _ ↦ ((memLp_mcIndicator hD).comp_measurePreserving
        (measurePreserving_eval _ k)).integrable one_le_two
    rw [integral_const_mul, integral_finsetSum Finset.univ h_int_k]
    have h_term : ∀ k : Fin K, ∫ x : Fin K → EuclideanSpace ℝ (Fin M),
        mcIndicator D i (x k) ∂πK = ν.real (D i) := by
      intro k
      have hk_mp := measurePreserving_eval (fun _ : Fin K ↦ ν) k
      rw [← integral_mcIndicator hD]
      exact hk_mp.hasLaw.integral_comp (measurable_mcIndicator hD).aestronglyMeasurable
    simp_rw [h_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    field_simp [hK_ne]
  rw [← h_int_πK]
  exact h_eval_i.hasLaw.integral_comp
    (measurable_mcSymbolEstimator (K := K) hD).aestronglyMeasurable

/-- Unbiasedness of the overall Monte Carlo estimator $G$:
$\mathbb{E}[G] = \frac{1}{M}\sum_{i=0}^{M-1} \mathbb{P}(\mathbf{V} \in D_i) = P_c = 1 - P_e$. -/
theorem integral_mcEstimator {M K : ℕ} (hK : 0 < K) (hM : 0 < M)
    {D : Fin M → Set (EuclideanSpace ℝ (Fin M))} (hD : ∀ i, MeasurableSet (D i)) :
    ∫ ω, mcEstimator D ω ∂(mcSampleMeasure M K) =
      (1 / (M : ℝ)) * ∑ i : Fin M,
        (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)).real (D i) := by
  have _ := hM
  have h_int_i : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      Integrable (fun ω : mcSampleSpace M K ↦ mcSymbolEstimator D i ω) (mcSampleMeasure M K) :=
    fun i _ ↦ ((memLp_mcSymbolEstimator_slice (K := K) (hD i)).comp_measurePreserving
      (measurePreserving_eval _ i)).integrable one_le_two
  change ∫ ω, (1 / (M : ℝ)) * ∑ i : Fin M, mcSymbolEstimator D i ω ∂(mcSampleMeasure M K) = _
  rw [integral_const_mul, integral_finsetSum Finset.univ h_int_i]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact integral_mcSymbolEstimator hK (hD i)

/-- Bernoulli variance of the decision-region indicator:
$\mathrm{Var}[g_i(\mathbf{V})] = p_i(1 - p_i)$ where $p_i = \mathbb{P}(\mathbf{V} \in D_i)$. -/
theorem variance_mcIndicator {M : ℕ} {D : Fin M → Set (EuclideanSpace ℝ (Fin M))}
    {i : Fin M} (hD : MeasurableSet (D i)) :
    Var[mcIndicator D i; multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)] =
      (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)).real (D i) *
        (1 - (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)).real (D i)) := by
  have h_sq : (fun v ↦ mcIndicator D i v ^ 2) = mcIndicator D i := by
    ext v
    by_cases hv : v ∈ D i <;> simp [mcIndicator, hv]
  rw [variance_eq_sub (memLp_mcIndicator hD)]
  simp only [Pi.pow_apply]
  rw [h_sq, integral_mcIndicator hD]
  ring

/-- Variance of the per-symbol Monte Carlo estimator $G_i$:
$\mathrm{Var}[G_i] = \frac{1}{K} p_i(1 - p_i)$. -/
theorem variance_mcSymbolEstimator {M K : ℕ} (hK : 0 < K)
    {D : Fin M → Set (EuclideanSpace ℝ (Fin M))} {i : Fin M} (hD : MeasurableSet (D i)) :
    Var[mcSymbolEstimator D i; mcSampleMeasure M K] =
      (1 / (K : ℝ)) *
        ((multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)).real (D i) *
          (1 - (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)).real (D i))) := by
  let ν := multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)
  let πK := Measure.pi fun _ : Fin K ↦ ν
  have h_eval_i : MeasurePreserving (Function.eval i) (mcSampleMeasure M K) πK :=
    measurePreserving_eval _ i
  have h_var_map : Var[(fun x : Fin K → EuclideanSpace ℝ (Fin M) ↦
      (1 / (K : ℝ)) * ∑ k : Fin K, mcIndicator D i (x k)); πK] =
      Var[mcSymbolEstimator D i; mcSampleMeasure M K] := by
    rw [← h_eval_i.map_eq]
    exact variance_map (measurable_mcSymbolEstimator (K := K) hD).aemeasurable
      (measurable_pi_apply i).aemeasurable
  rw [← h_var_map, variance_const_mul]
  have h_sum_fn : (fun x : Fin K → EuclideanSpace ℝ (Fin M) ↦
      ∑ k : Fin K, mcIndicator D i (x k)) =
      ∑ k : Fin K, fun x : Fin K → EuclideanSpace ℝ (Fin M) ↦ mcIndicator D i (x k) := by
    ext x
    simp
  rw [h_sum_fn, ProbabilityTheory.variance_sum_pi (fun _ : Fin K ↦ memLp_mcIndicator hD)]
  simp_rw [variance_mcIndicator hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp [hK_ne]

/-- Exact variance of the overall Monte Carlo estimator $G$:
$\mathrm{Var}[G] = \frac{1}{K M^2}\sum_{i=0}^{M-1} p_i(1 - p_i)$. -/
theorem variance_mcEstimator {M K : ℕ} (hK : 0 < K) (hM : 0 < M)
    {D : Fin M → Set (EuclideanSpace ℝ (Fin M))} (hD : ∀ i, MeasurableSet (D i)) :
    Var[mcEstimator D; mcSampleMeasure M K] =
      (1 / ((K : ℝ) * (M : ℝ) ^ 2)) *
        ∑ i : Fin M, (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)).real (D i) *
          (1 - (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)).real (D i)) := by
  have _ := hM
  have h_def : mcEstimator (K := K) D =
      fun ω ↦ (1 / (M : ℝ)) * ∑ i : Fin M, mcSymbolEstimator D i ω := rfl
  rw [h_def, variance_const_mul]
  have h_sum_fn : (fun ω : mcSampleSpace M K ↦ ∑ i : Fin M, mcSymbolEstimator D i ω) =
      ∑ i : Fin M, fun ω : mcSampleSpace M K ↦
        (1 / (K : ℝ)) * ∑ k : Fin K, mcIndicator D i (ω i k) := by
    ext ω
    simp [mcSymbolEstimator]
  rw [h_sum_fn]
  have h_pi_var := ProbabilityTheory.variance_sum_pi
    (μ := fun _ : Fin M ↦
      Measure.pi fun _ : Fin K ↦ multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ))
    (X := fun i (x : Fin K → EuclideanSpace ℝ (Fin M)) ↦
      (1 / (K : ℝ)) * ∑ k : Fin K, mcIndicator D i (x k))
    (fun i : Fin M ↦ memLp_mcSymbolEstimator_slice (K := K) (hD i))
  change (1 / (M : ℝ)) ^ 2 * Var[∑ i : Fin M, fun ω : mcSampleSpace M K ↦
    (1 / (K : ℝ)) * ∑ k : Fin K, mcIndicator D i (ω i k);
    Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin K ↦
      multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)] = _
  rw [h_pi_var]
  have h_term : ∀ i : Fin M,
      Var[(fun x : Fin K → EuclideanSpace ℝ (Fin M) ↦
        (1 / (K : ℝ)) * ∑ k : Fin K, mcIndicator D i (x k));
        Measure.pi fun _ : Fin K ↦ multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)] =
      (1 / (K : ℝ)) *
        ((multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)).real (D i) *
          (1 - (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)).real (D i))) := by
    intro i
    have h_eval_i : MeasurePreserving (Function.eval i) (mcSampleMeasure M K)
        (Measure.pi fun _ : Fin K ↦ multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)) :=
      measurePreserving_eval _ i
    have h_eq : Var[(fun x : Fin K → EuclideanSpace ℝ (Fin M) ↦
        (1 / (K : ℝ)) * ∑ k : Fin K, mcIndicator D i (x k));
        Measure.pi fun _ : Fin K ↦ multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)] =
        Var[mcSymbolEstimator D i; mcSampleMeasure M K] := by
      rw [← h_eval_i.map_eq]
      exact variance_map (measurable_mcSymbolEstimator (K := K) (hD i)).aemeasurable
        (measurable_pi_apply i).aemeasurable
    rw [h_eq, variance_mcSymbolEstimator hK (hD i)]
  simp_rw [h_term, ← Finset.mul_sum]
  ring

/-- Upper bound on the variance of the Monte Carlo estimator in terms of the average symbol error
probability $P_e = 1 - \frac{1}{M}\sum_{i=0}^{M-1} p_i$:
$\mathrm{Var}[G] \le \frac{P_e}{K M}$. -/
theorem variance_mcEstimator_le_errorProb {M K : ℕ} (hK : 0 < K) (hM : 0 < M)
    {D : Fin M → Set (EuclideanSpace ℝ (Fin M))} (hD : ∀ i, MeasurableSet (D i)) :
    Var[mcEstimator D; mcSampleMeasure M K] ≤
      (1 - (1 / (M : ℝ)) * ∑ i : Fin M,
        (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)).real (D i)) /
        ((K : ℝ) * (M : ℝ)) := by
  let ν := multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h_sum_le : ∑ i : Fin M, ν.real (D i) * (1 - ν.real (D i)) ≤
      ∑ i : Fin M, (1 - ν.real (D i)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hp0 : 0 ≤ ν.real (D i) := measureReal_nonneg
    have hp1 : ν.real (D i) ≤ 1 := by
      calc ν.real (D i) ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
    nlinarith
  have h_pe_eq : ∑ i : Fin M, (1 - ν.real (D i)) =
      (M : ℝ) * (1 - (1 / (M : ℝ)) * ∑ i : Fin M, ν.real (D i)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    field_simp [hM_pos.ne']
  rw [variance_mcEstimator hK hM hD]
  have h_nonneg : 0 ≤ (1 : ℝ) / ((K : ℝ) * (M : ℝ) ^ 2) := by positivity
  calc (1 / ((K : ℝ) * (M : ℝ) ^ 2)) * ∑ i : Fin M, ν.real (D i) * (1 - ν.real (D i))
      ≤ (1 / ((K : ℝ) * (M : ℝ) ^ 2)) *
          ((M : ℝ) * (1 - (1 / (M : ℝ)) * ∑ i : Fin M, ν.real (D i))) := by
        rw [← h_pe_eq]
        exact mul_le_mul_of_nonneg_left h_sum_le h_nonneg
    _ = (1 - (1 / (M : ℝ)) * ∑ i : Fin M, ν.real (D i)) / ((K : ℝ) * (M : ℝ)) := by
        field_simp [hK_pos.ne', hM_pos.ne']

/-- Chebyshev concentration inequality for the Monte Carlo estimator $G$:
$\Pr\left\{|G - \mathbb{E}[G]| \ge \sqrt{\mathrm{Var}[G]/\delta}\right\} \le \delta$. -/
theorem mcEstimator_chebyshev {M K : ℕ}
    {D : Fin M → Set (EuclideanSpace ℝ (Fin M))} (hD : ∀ i, MeasurableSet (D i))
    {δ : ℝ} (hδ : 0 < δ) (hvar : 0 < Var[mcEstimator D; mcSampleMeasure M K]) :
    (mcSampleMeasure M K).real
      {ω | √(Var[mcEstimator D; mcSampleMeasure M K] / δ) ≤
        |mcEstimator D ω - ∫ ω', mcEstimator D ω' ∂(mcSampleMeasure M K)|} ≤ δ := by
  let c := √(Var[mcEstimator D; mcSampleMeasure M K] / δ)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hvar hδ)
  have hc_sq : c ^ 2 = Var[mcEstimator D; mcSampleMeasure M K] / δ :=
    Real.sq_sqrt (div_pos hvar hδ).le
  have h_cheb := ProbabilityTheory.meas_ge_le_variance_div_sq
    (μ := mcSampleMeasure M K) (memLp_mcEstimator (K := K) hD) hc
  have h_real : (mcSampleMeasure M K).real {ω | c ≤ |mcEstimator D ω -
      (mcSampleMeasure M K)[mcEstimator D]|} ≤
      (ENNReal.ofReal (Var[mcEstimator D; mcSampleMeasure M K] / c ^ 2)).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h_cheb
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg c)), hc_sq,
    div_div_cancel₀ hvar.ne'] at h_real
  exact h_real

/-- Chebyshev tail bound in terms of the error probability $P_e = 1 - \mathbb{E}[G]$ and the
estimated error probability $\hat{P}_e = 1 - G$:
$\Pr\left\{|P_e - \hat{P}_e| \ge \sqrt{\frac{P_e}{K M \delta}}\right\} \le \delta$. -/
theorem mcEstimator_chebyshev_errorProb {M K : ℕ} (hK : 0 < K) (hM : 0 < M)
    {D : Fin M → Set (EuclideanSpace ℝ (Fin M))} (hD : ∀ i, MeasurableSet (D i))
    {δ : ℝ} (hδ : 0 < δ)
    (hPe : 0 < 1 - (1 / (M : ℝ)) * ∑ i : Fin M,
      (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)).real (D i)) :
    let errorProb := 1 - (1 / (M : ℝ)) * ∑ i : Fin M,
      (multivariateGaussian 0 (1 : Matrix (Fin M) (Fin M) ℝ)).real (D i)
    (mcSampleMeasure M K).real
      {ω | √(errorProb / ((K : ℝ) * (M : ℝ) * δ)) ≤
        |errorProb - (1 - mcEstimator D ω)|} ≤ δ := by
  intro errorProb
  have hPe_ne : errorProb ≠ 0 := hPe.ne'
  have hKM_pos : (0 : ℝ) < (K : ℝ) * (M : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hM)
  let c := √(errorProb / ((K : ℝ) * (M : ℝ) * δ))
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hPe (mul_pos hKM_pos hδ))
  have hc_sq : c ^ 2 = errorProb / ((K : ℝ) * (M : ℝ) * δ) :=
    Real.sq_sqrt (div_pos hPe (mul_pos hKM_pos hδ)).le
  have h_abs_eq : ∀ ω : mcSampleSpace M K,
      |errorProb - (1 - mcEstimator D ω)| =
        |mcEstimator D ω - (mcSampleMeasure M K)[mcEstimator D]| := by
    intro ω
    have hint : (mcSampleMeasure M K)[mcEstimator D] = 1 - errorProb := by
      dsimp only [errorProb]
      rw [integral_mcEstimator hK hM hD]
      ring
    rw [hint]
    have h_eq_sub : errorProb - (1 - mcEstimator D ω) = mcEstimator D ω - (1 - errorProb) := by
      ring
    rw [h_eq_sub]
  have h_set_eq : {ω : mcSampleSpace M K | c ≤ |errorProb - (1 - mcEstimator D ω)|} =
      {ω : mcSampleSpace M K | c ≤ |mcEstimator D ω - (mcSampleMeasure M K)[mcEstimator D]|} := by
    ext ω
    simp [h_abs_eq ω]
  have h_cheb := ProbabilityTheory.meas_ge_le_variance_div_sq
    (μ := mcSampleMeasure M K) (memLp_mcEstimator (K := K) hD) hc
  have h_real : (mcSampleMeasure M K).real {ω | c ≤ |mcEstimator D ω -
      (mcSampleMeasure M K)[mcEstimator D]|} ≤
      (ENNReal.ofReal (Var[mcEstimator D; mcSampleMeasure M K] / c ^ 2)).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h_cheb
  rw [← h_set_eq, ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg c))] at h_real
  have h_var_le : Var[mcEstimator D; mcSampleMeasure M K] ≤ errorProb / ((K : ℝ) * (M : ℝ)) :=
    variance_mcEstimator_le_errorProb hK hM hD
  have h_div_le : Var[mcEstimator D; mcSampleMeasure M K] / c ^ 2 ≤ δ := by
    calc Var[mcEstimator D; mcSampleMeasure M K] / c ^ 2
        ≤ (errorProb / ((K : ℝ) * (M : ℝ))) / c ^ 2 :=
          div_le_div_of_nonneg_right h_var_le (sq_nonneg c)
      _ = (errorProb / ((K : ℝ) * (M : ℝ))) / (errorProb / ((K : ℝ) * (M : ℝ) * δ)) := by
          rw [hc_sq]
      _ = δ := by
          field_simp [hPe_ne, hKM_pos.ne', hδ.ne']
  exact h_real.trans h_div_le

/-- Monte Carlo sample-count equivalence:
$\sqrt{\frac{P_e}{K M \delta}} = \epsilon P_e \iff K M = \frac{1}{\delta \epsilon^2 P_e}$. -/
theorem mcSampleCount_formula {sampleCount δ ε errorProb : ℝ}
    (hN : 0 < sampleCount) (hδ : 0 < δ) (hε : 0 < ε) (hPe : 0 < errorProb) :
    √(errorProb / (sampleCount * δ)) = ε * errorProb ↔
      sampleCount = 1 / (δ * ε ^ 2 * errorProb) := by
  have hεPe : 0 < ε * errorProb := mul_pos hε hPe
  constructor
  · intro h
    have hsq : errorProb / (sampleCount * δ) = (ε * errorProb) ^ 2 := by
      rw [← h, Real.sq_sqrt (div_nonneg hPe.le (mul_pos hN hδ).le)]
    rw [div_eq_iff (mul_pos hN hδ).ne'] at hsq
    have h_nz : δ * ε ^ 2 * errorProb ≠ 0 := by positivity
    rw [eq_div_iff h_nz]
    linarith [show (ε * errorProb) ^ 2 * (sampleCount * δ) =
      sampleCount * (δ * ε ^ 2 * errorProb) * errorProb by ring,
      mul_right_cancel₀ hPe.ne' (show sampleCount * (δ * ε ^ 2 * errorProb) * errorProb =
        1 * errorProb by linarith)]
  · intro h
    rw [h]
    have h_eq : errorProb / (1 / (δ * ε ^ 2 * errorProb) * δ) = (ε * errorProb) ^ 2 := by
      field_simp [hδ.ne', hε.ne', hPe.ne']
    rw [h_eq, Real.sqrt_sq hεPe.le]

/-- Replacing $P_e$ by the smaller orthogonal-signaling error probability $p_e < P_e$ yields an
over-estimate of the required sample count:
$\frac{1}{\delta \epsilon^2 P_e} < \frac{1}{\delta \epsilon^2 p_e}$. -/
theorem mcSampleCount_ortho_overestimate {δ ε orthoErrorProb errorProb : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hpe : 0 < orthoErrorProb) (hlt : orthoErrorProb < errorProb) :
    1 / (δ * ε ^ 2 * errorProb) < 1 / (δ * ε ^ 2 * orthoErrorProb) := by
  have h_coeff : 0 < δ * ε ^ 2 := mul_pos hδ (sq_pos_of_pos hε)
  exact one_div_lt_one_div_of_lt (mul_pos h_coeff hpe) (mul_lt_mul_of_pos_left hlt h_coeff)

/-- Numerical specialization of the Monte Carlo sample-count formula for confidence parameter
$\delta = 0.01$ and relative tolerance $\epsilon = 0.01$:
$\frac{1}{\delta \epsilon^2 p_e} = \frac{10^6}{p_e}$. -/
theorem mcSampleCount_numerical (orthoErrorProb : ℝ) :
    1 / ((0.01 : ℝ) * (0.01 : ℝ) ^ 2 * orthoErrorProb) = 10 ^ 6 / orthoErrorProb := by
  have h_num : (1 : ℝ) / ((0.01 : ℝ) * (0.01 : ℝ) ^ 2) = 10 ^ 6 := by norm_num
  calc 1 / ((0.01 : ℝ) * (0.01 : ℝ) ^ 2 * orthoErrorProb)
      = (1 / ((0.01 : ℝ) * (0.01 : ℝ) ^ 2)) / orthoErrorProb := by ring
    _ = 10 ^ 6 / orthoErrorProb := by rw [h_num]

end Papers.arxiv_2503_07765
