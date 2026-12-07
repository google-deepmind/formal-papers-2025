module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Asheesh Kumar Yadav, Himanshu Kumar,
Saurabh Verma, and Bilel Selmi, "Barnsley-Navascués fractal operators on Banach spaces on the
Sierpiński gasket", arXiv:2508.14436 (v2), https://arxiv.org/abs/2508.14436.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2508_14436.SierpinskiGasket

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Probability.StrongLaw

/-!
# Self-Similar Measures $\nu_p$ and Non-Inclusion of $\mathcal{L}_q(SG, \nu_p)$ Spaces

This module formalizes probability weight vectors $p = (p_0, p_1, p_2)$, Bernoulli product
measures on $\{0, 1, 2\}^{\mathbb{N}}$, the self-similar Borel probability measure $\nu_p$
supported on the Sierpiński gasket $SG$, its $N$-fold self-similarity equation, atomlessness,
cell-measure formulas, infinite-dimensionality of $L^q(SG, \nu_p)$, and mutual singularity with
non-inclusion of $\mathcal{L}_q(SG, \nu_p)$ spaces for distinct weight vectors $p \ne p'$ from
Section 3.4 of Asheesh Kumar Yadav, Himanshu Kumar, Saurabh Verma, and Bilel Selmi,
*Barnsley-Navascués fractal operators on Banach spaces on the Sierpiński gasket*
(`arXiv:2508.14436v2`).

## Main declarations

- **Probability weight vectors and word weights**:
  `Papers.arxiv_2508_14436.SGProbVec`, `Papers.arxiv_2508_14436.sgUniformProbVec`,
  `Papers.arxiv_2508_14436.sgWordWeight`, `Papers.arxiv_2508_14436.sgWordWeight_eq_wordProd`,
  `Papers.arxiv_2508_14436.sgWordWeight_pos`, `Papers.arxiv_2508_14436.sum_sgWordWeight`.
- **Self-similar measure $\nu_p$ and structural properties**:
  `Papers.arxiv_2508_14436.sgStepMeasure`, `Papers.arxiv_2508_14436.sgBernoulliMeasure`,
  `Papers.arxiv_2508_14436.sgCodingSubMap`, `Papers.arxiv_2508_14436.sgSelfSimilarMeasure`,
  `Papers.arxiv_2508_14436.sgSelfSimilarMeasure_eq_sum`,
  `Papers.arxiv_2508_14436.sgSelfSimilarMeasure_eq_sum_word`,
  `Papers.arxiv_2508_14436.isSelfSimilarMeasure_sgAmbientMeasure`,
  `Papers.arxiv_2508_14436.nullSingletonClass_sgSelfSimilarMeasure`,
  `Papers.arxiv_2508_14436.sgSelfSimilarMeasure_sgVertexSet`,
  `Papers.arxiv_2508_14436.sgSelfSimilarMeasure_sgCell_inter_eq_zero`,
  `Papers.arxiv_2508_14436.restrict_sgCellSet_sgSelfSimilarMeasure`,
  `Papers.arxiv_2508_14436.sgSelfSimilarMeasure_sgCell`,
  `Papers.arxiv_2508_14436.sgSelfSimilarMeasure_sgCell_pos`,
  `Papers.arxiv_2508_14436.not_finiteDimensional_Lp_sgSelfSimilarMeasure`.
- **Mutual singularity and non-inclusion of Lebesgue spaces**:
  `Papers.arxiv_2508_14436.mutuallySingular_sgSelfSimilarMeasure`,
  `Papers.arxiv_2508_14436.sgSelfSimilarMeasure_ne_of_ne`,
  `Papers.arxiv_2508_14436.exists_memLp_and_not_memLp_of_ne`.

## Source correspondence

- Self-similar Borel probability measure $\nu_p = \sum_{i=1}^3 p_i \nu_p \circ L_i^{-1}$ on $SG$
  (`main2.tex`, Section 3.4, lines 667–691, `arXiv:2508.14436v2`):
  `SGProbVec`, `sgWordWeight`, `sgStepMeasure`, `sgBernoulliMeasure`, `sgSelfSimilarMeasure`,
  `sgSelfSimilarMeasure_eq_sum`, `sgSelfSimilarMeasure_eq_sum_word`,
  `isSelfSimilarMeasure_sgAmbientMeasure`, `sgSelfSimilarMeasure_sgCell`.
- Mutual singularity of $\nu_p$ and $\nu_{p'}$ and non-inclusion of $\mathcal{L}_q(SG, \nu_p)$ and
  $\mathcal{L}_q(SG, \nu_{p'})$ for $p \ne p'$ (`main2.tex`,
  Section 3.4, lines 692–724, `arXiv:2508.14436v2`): `mutuallySingular_sgSelfSimilarMeasure`,
  `sgSelfSimilarMeasure_ne_of_ne`, `exists_memLp_and_not_memLp_of_ne`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_14436

open Dynamics MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- Local Borel measurable-space instance on `EuclideanSpace ℝ (Fin 2)`. -/
local instance instMeasurableSpaceEuclideanTwo : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) :=
  borel (EuclideanSpace ℝ (Fin 2))

/-- Local `BorelSpace` instance matching `instMeasurableSpaceEuclideanTwo`. -/
local instance instBorelSpaceEuclideanTwo : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩

section ProbVecAndWeights

/-- A strictly positive probability vector $p = (p_0, p_1, p_2) \in (0, 1)^3$ with
$p_0 + p_1 + p_2 = 1$ weighting the three contractions of the Sierpiński gasket IFS. -/
@[ext]
structure SGProbVec where
  /-- Probability weights assigned to the three branches `0, 1, 2 : Fin 3`. -/
  weights : Fin 3 → ℝ
  /-- Strict positivity $p_i > 0$ of each branch weight. -/
  pos : ∀ i : Fin 3, 0 < weights i
  /-- Normalization $p_0 + p_1 + p_2 = 1$. -/
  sum_eq_one : ∑ i : Fin 3, weights i = 1

lemma SGProbVec.nonneg (p : SGProbVec) (i : Fin 3) : 0 ≤ p.weights i := (p.pos i).le

lemma SGProbVec.lt_one (p : SGProbVec) (i : Fin 3) : p.weights i < 1 := by
  have hsum := p.sum_eq_one
  rw [Fin.sum_univ_three] at hsum
  have h0 := p.pos 0
  have h1 := p.pos 1
  have h2 := p.pos 2
  fin_cases i <;> dsimp <;> linarith

lemma SGProbVec.le_one (p : SGProbVec) (i : Fin 3) : p.weights i ≤ 1 := (p.lt_one i).le

/-- The uniform probability vector $(1/3, 1/3, 1/3)$ on `Fin 3`. -/
noncomputable def sgUniformProbVec : SGProbVec where
  weights := fun _ ↦ 1 / 3
  pos := fun _ ↦ by norm_num
  sum_eq_one := by simp

noncomputable instance instInhabitedSGProbVec : Inhabited SGProbVec := ⟨sgUniformProbVec⟩

/-- Multiplicative word weight $p_w = \prod_{k = 0}^{N - 1} p_{w_k}$ associated with a probability
vector `p : SGProbVec` and a length-$N$ word `w : Fin N → Fin 3`. -/
def sgWordWeight (p : SGProbVec) {N : ℕ} (w : Fin N → Fin 3) : ℝ :=
  ∏ k : Fin N, p.weights (w k)

lemma sgWordWeight_def (p : SGProbVec) {N : ℕ} (w : Fin N → Fin 3) :
    sgWordWeight p w = ∏ k : Fin N, p.weights (w k) := rfl

@[simp, grind =] lemma sgWordWeight_zero (p : SGProbVec) (w : Fin 0 → Fin 3) :
    sgWordWeight p w = 1 := by
  simp [sgWordWeight]

/-- Agreement of `sgWordWeight p w` with `Dynamics.wordProd p.weights (List.ofFn w)`. -/
theorem sgWordWeight_eq_wordProd (p : SGProbVec) {N : ℕ} (w : Fin N → Fin 3) :
    sgWordWeight p w = wordProd p.weights (List.ofFn w) := by
  rw [sgWordWeight_def, wordProd_def, List.map_ofFn, Function.comp_def, List.prod_ofFn]

/-- Strict positivity $p_w > 0$ of every word weight. -/
theorem sgWordWeight_pos (p : SGProbVec) {N : ℕ} (w : Fin N → Fin 3) : 0 < sgWordWeight p w :=
  Finset.prod_pos fun k _ ↦ p.pos (w k)

lemma sgWordWeight_nonneg (p : SGProbVec) {N : ℕ} (w : Fin N → Fin 3) : 0 ≤ sgWordWeight p w :=
  (sgWordWeight_pos p w).le

/-- Total weight normalization $\sum_{w \in (\mathrm{Fin}\,3)^N} p_w = 1$. -/
theorem sum_sgWordWeight (p : SGProbVec) (N : ℕ) :
    ∑ w : Fin N → Fin 3, sgWordWeight p w = 1 := by
  simp only [sgWordWeight_def, ← Fintype.prod_sum, p.sum_eq_one, Finset.prod_const_one]

private def sgMaxWeight (p : SGProbVec) : ℝ :=
  max (p.weights 0) (max (p.weights 1) (p.weights 2))

private lemma le_sgMaxWeight (p : SGProbVec) (i : Fin 3) : p.weights i ≤ sgMaxWeight p := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private lemma sgMaxWeight_lt_one (p : SGProbVec) : sgMaxWeight p < 1 :=
  max_lt (p.lt_one 0) (max_lt (p.lt_one 1) (p.lt_one 2))

end ProbVecAndWeights

section SelfSimilarMeasureConstruction

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma isProbabilityMeasure_of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) where
  measure_univ := by
    rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Single-step discrete probability measure $\sum_{i = 0}^2 p_i \delta_i$ on `Fin 3`. -/
noncomputable def sgStepMeasure (p : SGProbVec) : Measure (Fin 3) :=
  ∑ i : Fin 3, ENNReal.ofReal (p.weights i) • Measure.dirac i

lemma sgStepMeasure_def (p : SGProbVec) :
    sgStepMeasure p = ∑ i : Fin 3, ENNReal.ofReal (p.weights i) • Measure.dirac i := rfl

lemma sgStepMeasure_apply (p : SGProbVec) (s : Set (Fin 3)) :
    sgStepMeasure p s = ∑ i : Fin 3, ENNReal.ofReal (p.weights i) * s.indicator 1 i := by
  rw [sgStepMeasure_def, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (Set.toFinite s).measurableSet]

@[simp, grind =] lemma sgStepMeasure_singleton (p : SGProbVec) (i : Fin 3) :
    sgStepMeasure p {i} = ENNReal.ofReal (p.weights i) := by
  classical
  rw [sgStepMeasure_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

instance instIsProbabilityMeasure_sgStepMeasure (p : SGProbVec) :
    IsProbabilityMeasure (sgStepMeasure p) where
  measure_univ := by
    rw [sgStepMeasure_apply]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ p.nonneg i), p.sum_eq_one, ENNReal.ofReal_one]

/-- Infinite product Bernoulli measure $\bigotimes_{n \in \mathbb{N}} \mu_p$ on
$\mathbb{N} \to \mathrm{Fin}\,3$. -/
noncomputable def sgBernoulliMeasure (p : SGProbVec) : Measure (ℕ → Fin 3) :=
  Measure.infinitePi (fun _ : ℕ ↦ sgStepMeasure p)

lemma sgBernoulliMeasure_def (p : SGProbVec) :
    sgBernoulliMeasure p = Measure.infinitePi (fun _ : ℕ ↦ sgStepMeasure p) := rfl

instance instIsProbabilityMeasure_sgBernoulliMeasure (p : SGProbVec) :
    IsProbabilityMeasure (sgBernoulliMeasure p) := by
  rw [sgBernoulliMeasure_def]; infer_instance

private lemma continuous_sgCodingMap : Continuous sgCodingMap := by
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    have h1 : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) :=
      funext fun n ↦ pow_succ (1 / 2 : ℝ) n
    rw [h1]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have h0 : sgVertex 0 = 0 := by ext k; fin_cases k <;> simp
  have hv_le : ∀ i : Fin 3, ‖sgVertex i‖ ≤ 1 := by
    intro i
    fin_cases i
    · simp [h0]
    · have h1 := dist_sgVertex_eq_one (i := 1) (j := 0) (by decide)
      rw [h0, dist_zero_right] at h1; exact h1.le
    · have h2 := dist_sgVertex_eq_one (i := 2) (j := 0) (by decide)
      rw [h0, dist_zero_right] at h2; exact h2.le
  refine continuous_tsum
    (fun n ↦ ((continuous_of_discreteTopology (f := sgVertex)).comp (continuous_apply n)).const_smul
      ((1 / 2 : ℝ) ^ (n + 1)))
    hgeom fun n ω ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (hv_le (ω n))

/-- Symbolic coding map $\pi : (\mathbb{N} \to \mathrm{Fin}\,3) \to SG$ taking values in the
subtype `sierpinskiGasket`. -/
noncomputable def sgCodingSubMap (ω : ℕ → Fin 3) : sierpinskiGasket :=
  ⟨sgCodingMap ω, isCodingMap_sgCodingMap.mem_attractor ω⟩

@[simp, grind =] lemma coe_sgCodingSubMap (ω : ℕ → Fin 3) :
    (sgCodingSubMap ω : EuclideanSpace ℝ (Fin 2)) = sgCodingMap ω := rfl

lemma continuous_sgCodingSubMap : Continuous sgCodingSubMap :=
  continuous_sgCodingMap.subtype_mk _

lemma measurable_sgCodingSubMap : Measurable sgCodingSubMap :=
  continuous_sgCodingSubMap.measurable

/-- Self-similar Borel probability measure $\nu_p := \pi_*(\bigotimes_{n \in \mathbb{N}} \mu_p)$
supported on the Sierpiński gasket `sierpinskiGasket`. -/
noncomputable def sgSelfSimilarMeasure (p : SGProbVec) : Measure sierpinskiGasket :=
  (sgBernoulliMeasure p).map sgCodingSubMap

lemma sgSelfSimilarMeasure_def (p : SGProbVec) :
    sgSelfSimilarMeasure p = (sgBernoulliMeasure p).map sgCodingSubMap := rfl

instance instIsProbabilityMeasure_sgSelfSimilarMeasure (p : SGProbVec) :
    IsProbabilityMeasure (sgSelfSimilarMeasure p) :=
  isProbabilityMeasure_of_map measurable_sgCodingSubMap

end SelfSimilarMeasureConstruction

section SelfSimilarityAndCellMeasures

private lemma measurable_seqPrepend (i : Fin 3) : Measurable (seqPrepend i) := by
  refine Measurable.of_eval fun n ↦ ?_
  cases n with
  | zero => exact measurable_const
  | succ m => exact measurable_pi_apply m

private lemma sgBernoulliMeasure_eq_sum (p : SGProbVec) :
    sgBernoulliMeasure p =
      ∑ i : Fin 3, ENNReal.ofReal (p.weights i) • (sgBernoulliMeasure p).map (seqPrepend i) := by
  symm
  rw [sgBernoulliMeasure_def]
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ sgStepMeasure p) fun s t ht ↦ ?_
  let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
  have hs'_img : s'.image Nat.succ = s.erase 0 := by
    ext k
    simp only [Finset.mem_image, Finset.mem_preimage, s', Finset.mem_erase]
    cases k with
    | zero => simp
    | succ m => simp
  have hprod_erase :
      ∏ m ∈ s', sgStepMeasure p (t (m + 1)) = ∏ k ∈ s.erase 0, sgStepMeasure p (t k) := by
    rw [← hs'_img, Finset.prod_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  have hmeas_pi : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun _ _ ↦ ht _
  rw [measure_finset_sum_apply]
  have hterm : ∀ i : Fin 3,
      (ENNReal.ofReal (p.weights i) •
        (Measure.infinitePi fun _ : ℕ ↦ sgStepMeasure p).map (seqPrepend i))
        (Set.pi (s : Set ℕ) t) =
      ENNReal.ofReal (p.weights i) *
        (if 0 ∈ s then (t 0).indicator 1 i else 1) *
        ∏ m ∈ s', sgStepMeasure p (t (m + 1)) := by
    intro i
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_seqPrepend i) hmeas_pi]
    by_cases h0 : 0 ∈ s
    · by_cases hi0 : i ∈ t 0
      · have hpre : seqPrepend i ⁻¹' Set.pi (s : Set ℕ) t =
            Set.pi (s' : Set ℕ) fun m ↦ t (m + 1) := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_preimage, s']
          refine ⟨fun h m hm ↦ h (m + 1) hm, fun h k hk ↦ ?_⟩
          cases k with
          | zero => exact hi0
          | succ m => exact h m hk
        rw [hpre, Measure.infinitePi_pi _ (fun m _ ↦ ht (m + 1)), Set.indicator_of_mem hi0]
        simp [h0]
      · have hpre : seqPrepend i ⁻¹' Set.pi (s : Set ℕ) t = ∅ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_empty_iff_false,
            iff_false, not_forall]
          exact ⟨0, h0, hi0⟩
        rw [hpre, measure_empty, Set.indicator_of_notMem hi0]
        simp [h0]
    · have hpre : seqPrepend i ⁻¹' Set.pi (s : Set ℕ) t =
          Set.pi (s' : Set ℕ) fun m ↦ t (m + 1) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_preimage, s']
        refine ⟨fun h m hm ↦ h (m + 1) hm, fun h k hk ↦ ?_⟩
        cases k with
        | zero => exact (h0 hk).elim
        | succ m => exact h m hk
      rw [hpre, Measure.infinitePi_pi _ (fun m _ ↦ ht (m + 1))]
      simp [h0]
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases h0 : 0 ∈ s
  · simp only [h0, ↓reduceIte, ← sgStepMeasure_apply, hprod_erase]
    rw [← Finset.mul_prod_erase s (fun k ↦ sgStepMeasure p (t k)) h0]
  · simp only [h0, ↓reduceIte, mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ p.nonneg i),
      p.sum_eq_one, ENNReal.ofReal_one, one_mul, hprod_erase, Finset.erase_eq_of_notMem h0]

private lemma sgCodingSubMap_seqPrepend (i : Fin 3) (ω : ℕ → Fin 3) :
    sgCodingSubMap (seqPrepend i ω) = sgSubMap (fun _ : Fin 1 ↦ i) (sgCodingSubMap ω) := by
  ext1
  simp [sgSubMap_apply, sgTupleMap_def]

/-- Self-similarity equation
$\nu_p = \sum_{i \in \mathrm{Fin}\,3} p_i \, (L_i)_* \nu_p$ on `sierpinskiGasket`. -/
theorem sgSelfSimilarMeasure_eq_sum (p : SGProbVec) :
    sgSelfSimilarMeasure p =
      ∑ i : Fin 3, ENNReal.ofReal (p.weights i) •
        (sgSelfSimilarMeasure p).map (sgSubMap (fun _ : Fin 1 ↦ i)) := by
  rw [sgSelfSimilarMeasure_def]
  conv_lhs => rw [sgBernoulliMeasure_eq_sum p]
  rw [Measure.map_finset_sum measurable_sgCodingSubMap.aemeasurable]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.map_smul, Measure.map_map measurable_sgCodingSubMap (measurable_seqPrepend i),
    Measure.map_map (sgSubMap (fun _ : Fin 1 ↦ i)).continuous.measurable measurable_sgCodingSubMap]
  · congr 2
    exact funext (sgCodingSubMap_seqPrepend i)
  · exact measurable_sgCodingSubMap.aemeasurable

private lemma sgSubMap_cons (i : Fin 3) {N : ℕ} (u : Fin N → Fin 3) :
    sgSubMap (Fin.cons i u) = (sgSubMap (fun _ : Fin 1 ↦ i)).comp (sgSubMap u) := by
  ext x
  simp [sgSubMap_apply, sgTupleMap_def]

private lemma sgWordWeight_cons (p : SGProbVec) (i : Fin 3) {N : ℕ} (u : Fin N → Fin 3) :
    sgWordWeight p (Fin.cons i u) = p.weights i * sgWordWeight p u := by
  simp [sgWordWeight, Fin.prod_univ_succ]

/-- Iterated $N$-fold self-similarity equation
$\nu_p = \sum_{w \in (\mathrm{Fin}\,3)^N} p_w \, (L_w)_* \nu_p$ on `sierpinskiGasket`. -/
theorem sgSelfSimilarMeasure_eq_sum_word (p : SGProbVec) (N : ℕ) :
    sgSelfSimilarMeasure p =
      ∑ w : Fin N → Fin 3, ENNReal.ofReal (sgWordWeight p w) •
        (sgSelfSimilarMeasure p).map (sgSubMap w) := by
  induction N with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0 → Fin 3)) = {Fin.elim0} := by
      ext w
      exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim _ _), fun _ ↦ Finset.mem_univ _⟩
    have hid : sgSubMap (Fin.elim0 : Fin 0 → Fin 3) = ContinuousMap.id sierpinskiGasket := by
      ext x; simp [sgSubMap_apply, sgTupleMap_def]
    rw [huniv, Finset.sum_singleton, sgWordWeight_zero, ENNReal.ofReal_one, one_smul, hid,
      ContinuousMap.coe_id, Measure.map_id]
  | succ N ih =>
    have hsum :
        (∑ w : Fin (N + 1) → Fin 3, ENNReal.ofReal (sgWordWeight p w) •
          (sgSelfSimilarMeasure p).map (sgSubMap w)) =
        ∑ i : Fin 3, ∑ u : Fin N → Fin 3,
          ENNReal.ofReal (sgWordWeight p (Fin.cons i u)) •
            (sgSelfSimilarMeasure p).map (sgSubMap (Fin.cons i u)) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (N + 1) ↦ Fin 3)) _ _
        fun _ ↦ rfl).symm
    rw [hsum]
    conv_lhs => rw [sgSelfSimilarMeasure_eq_sum p]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [ih]
    rw [Measure.map_finset_sum (sgSubMap (fun _ : Fin 1 ↦ i)).continuous.measurable.aemeasurable,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Measure.map_smul, smul_smul, sgWordWeight_cons, ENNReal.ofReal_mul (p.nonneg i),
      sgSubMap_cons, ContinuousMap.coe_comp,
      Measure.map_map (sgSubMap (fun _ : Fin 1 ↦ i)).continuous.measurable
        (sgSubMap u).continuous.measurable]
    exact (sgSubMap (fun _ : Fin 1 ↦ i)).continuous.measurable.aemeasurable

/-- The infinite Bernoulli product measure `sgBernoulliMeasure p` has no atoms. -/
instance nullSingletonClass_sgBernoulliMeasure (p : SGProbVec) :
    NullSingletonClass (sgBernoulliMeasure p) where
  measure_singleton ω := by
    have htend_zero :
        Filter.Tendsto (fun n : ℕ ↦ (ENNReal.ofReal (sgMaxWeight p)) ^ n) Filter.atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (ENNReal.ofReal_lt_one.mpr (sgMaxWeight_lt_one p))
    refine le_antisymm (ge_of_tendsto' htend_zero fun n : ℕ ↦ ?_)
      (bot_le : 0 ≤ sgBernoulliMeasure p {ω})
    · have hsub : ({ω} : Set (ℕ → Fin 3)) ⊆
          Set.pi ((Finset.range n : Finset ℕ) : Set ℕ) (fun k ↦ {ω k}) := by
        intro τ hτ
        rw [Set.mem_singleton_iff.mp hτ]
        simp
      calc sgBernoulliMeasure p {ω}
          ≤ sgBernoulliMeasure p
              (Set.pi ((Finset.range n : Finset ℕ) : Set ℕ) (fun k ↦ {ω k})) :=
            measure_mono hsub
        _ = ∏ k ∈ Finset.range n, sgStepMeasure p {ω k} := by
            rw [sgBernoulliMeasure_def,
              Measure.infinitePi_pi _ (fun k _ ↦ (measurableSet_singleton (ω k)))]
        _ ≤ ∏ _k ∈ Finset.range n, ENNReal.ofReal (sgMaxWeight p) := by
            refine Finset.prod_le_prod fun k _ ↦ ?_
            rw [sgStepMeasure_singleton]
            exact ENNReal.ofReal_le_ofReal (le_sgMaxWeight p (ω k))
        _ = (ENNReal.ofReal (sgMaxWeight p)) ^ n := by simp

private lemma two_smul_sgVertex_eq_add_iff (i j k : Fin 3) :
    (2 : ℝ) • sgVertex i = sgVertex j + sgVertex k ↔ j = i ∧ k = i := by
  refine ⟨fun h ↦ ?_, fun ⟨hj, hk⟩ ↦ by rw [hj, hk, two_smul]⟩
  have h0 : 2 * (sgVertex i).ofLp 0 = (sgVertex j).ofLp 0 + (sgVertex k).ofLp 0 := by
    have := congr_arg (fun v ↦ v.ofLp 0) h
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at this; exact this
  have h1 : 2 * (sgVertex i).ofLp 1 = (sgVertex j).ofLp 1 + (sgVertex k).ofLp 1 := by
    have := congr_arg (fun v ↦ v.ofLp 1) h
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at this; exact this
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h0 h1 ⊢ <;> linarith

private lemma sgCodingMap_eq_sgVertex_imp_const {τ : ℕ → Fin 3} {i : Fin 3}
    (hτ : sgCodingMap τ = sgVertex i) : τ = fun _ : ℕ ↦ i := by
  have hstep : ∀ σ : ℕ → Fin 3, sgCodingMap σ = sgVertex i →
      σ 0 = i ∧ sgCodingMap (seqShift σ) = sgVertex i := by
    intro σ hσ
    have hmap : sgMap (σ 0) (sgCodingMap (seqShift σ)) = sgVertex i := by
      rw [← sgCodingMap_seqPrepend, seqPrepend_zero_seqShift, hσ]
    by_cases h0i : σ 0 = i
    · rw [h0i, ← sgMap_sgVertex_self i] at hmap
      exact ⟨h0i, isInjectiveIFS_sgMap i hmap⟩
    · have hmem : sgVertex i ∈
          sgCell (fun _ : Fin 1 ↦ σ 0) ∩ sgCell (fun _ : Fin 1 ↦ i) := by
        refine ⟨⟨sgCodingMap (seqShift σ), isCodingMap_sgCodingMap.mem_attractor _, ?_⟩,
          ⟨sgVertex i, sgVertex_mem_sierpinskiGasket i, ?_⟩⟩
        · simpa [sgTupleMap_def] using hmap
        · simp only [sgTupleMap_def, List.ofFn_succ, List.ofFn_zero, wordMap_singleton,
            sgMap_sgVertex_self]
      have hne_w : (fun _ : Fin 1 ↦ σ 0) ≠ (fun _ : Fin 1 ↦ i) := fun h ↦ h0i (congr_fun h 0)
      rw [sgCell_inter_sgCell_eq_of_ne hne_w] at hmem
      rcases hmem.1 with ⟨_, ⟨j, rfl⟩, hj⟩
      have hj2 : (2 : ℝ) • sgVertex i = sgVertex j + sgVertex (σ 0) := by
        have hj' : (1 / 2 : ℝ) • (sgVertex j + sgVertex (σ 0)) = sgVertex i := by
          simpa [sgTupleMap_def, sgMap_apply] using hj
        calc (2 : ℝ) • sgVertex i
            = (2 : ℝ) • ((1 / 2 : ℝ) • (sgVertex j + sgVertex (σ 0))) := by rw [hj']
          _ = sgVertex j + sgVertex (σ 0) := by
              rw [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
      exact (h0i ((two_smul_sgVertex_eq_add_iff i j (σ 0)).mp hj2).2).elim
  have hiter : ∀ n : ℕ, sgCodingMap (seqShift^[n] τ) = sgVertex i := by
    intro n
    induction n with
    | zero => exact hτ
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hstep _ ih).2
  funext n
  simpa [seqShift_iterate] using (hstep (seqShift^[n] τ) (hiter n)).1

private lemma sgCodingMap_eq_imp_eventually_const {ω₁ ω₂ : ℕ → Fin 3}
    (heq : sgCodingMap ω₁ = sgCodingMap ω₂) (hne : ω₁ ≠ ω₂) :
    ∃ (n : ℕ) (k : Fin 3), ∀ m ≥ n, ω₁ m = k := by
  classical
  have hex : ∃ n : ℕ, ω₁ n ≠ ω₂ n := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let n : ℕ := Nat.find hex
  have hn_ne : ω₁ n ≠ ω₂ n := Nat.find_spec hex
  have hlt_eq : ∀ k < n, ω₁ k = ω₂ k := fun k hk ↦ by
    by_contra hkne
    exact Nat.find_min hex hk hkne
  have hshift_eq : ∀ k ≤ n,
      sgCodingMap (seqShift^[k] ω₁) = sgCodingMap (seqShift^[k] ω₂) := by
    intro k hk
    induction k with
    | zero => simpa using heq
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      have hprev := ih hk_lt.le
      have h1 : sgMap (ω₁ k) (sgCodingMap (seqShift^[k + 1] ω₁)) =
          sgMap (ω₁ k) (sgCodingMap (seqShift^[k + 1] ω₂)) := by
        calc sgMap (ω₁ k) (sgCodingMap (seqShift^[k + 1] ω₁))
            = sgCodingMap (seqPrepend (ω₁ k) (seqShift^[k + 1] ω₁)) :=
                (sgCodingMap_seqPrepend _ _).symm
          _ = sgCodingMap (seqShift^[k] ω₁) := by
                congr 1; funext m; cases m <;> simp [seqShift_iterate, Nat.add_assoc, Nat.add_comm]
          _ = sgCodingMap (seqShift^[k] ω₂) := hprev
          _ = sgCodingMap (seqPrepend (ω₂ k) (seqShift^[k + 1] ω₂)) := by
                congr 1; funext m; cases m <;> simp [seqShift_iterate, Nat.add_assoc, Nat.add_comm]
          _ = sgMap (ω₂ k) (sgCodingMap (seqShift^[k + 1] ω₂)) := sgCodingMap_seqPrepend _ _
          _ = sgMap (ω₁ k) (sgCodingMap (seqShift^[k + 1] ω₂)) := by rw [hlt_eq k hk_lt]
      exact isInjectiveIFS_sgMap (ω₁ k) h1
  have hn_shift := hshift_eq n le_rfl
  have h0_eq : sgMap (ω₁ n) (sgCodingMap (seqShift^[n + 1] ω₁)) =
      sgMap (ω₂ n) (sgCodingMap (seqShift^[n + 1] ω₂)) := by
    have ha : seqPrepend (ω₁ n) (seqShift^[n + 1] ω₁) = seqShift^[n] ω₁ := by
      funext m; cases m <;> simp [seqShift_iterate, Nat.add_assoc, Nat.add_comm]
    have hb : seqPrepend (ω₂ n) (seqShift^[n + 1] ω₂) = seqShift^[n] ω₂ := by
      funext m; cases m <;> simp [seqShift_iterate, Nat.add_assoc, Nat.add_comm]
    rw [← sgCodingMap_seqPrepend, ha, ← sgCodingMap_seqPrepend, hb]
    exact hn_shift
  have hcell_inter : sgMap (ω₁ n) (sgCodingMap (seqShift^[n + 1] ω₁)) ∈
      sgCell (fun _ : Fin 1 ↦ ω₁ n) ∩ sgCell (fun _ : Fin 1 ↦ ω₂ n) := by
    refine ⟨⟨sgCodingMap (seqShift^[n + 1] ω₁), isCodingMap_sgCodingMap.mem_attractor _, ?_⟩,
      ⟨sgCodingMap (seqShift^[n + 1] ω₂), isCodingMap_sgCodingMap.mem_attractor _, ?_⟩⟩
    · simp only [sgTupleMap_def, List.ofFn_succ, List.ofFn_zero, wordMap_singleton]
    · simp only [sgTupleMap_def, List.ofFn_succ, List.ofFn_zero, wordMap_singleton, h0_eq]
  have hne_word : (fun _ : Fin 1 ↦ ω₁ n) ≠ (fun _ : Fin 1 ↦ ω₂ n) := fun h ↦
    hn_ne (congr_fun h 0)
  rw [sgCell_inter_sgCell_eq_of_ne hne_word] at hcell_inter
  rcases hcell_inter.1 with ⟨_, ⟨i, rfl⟩, hv⟩
  have hcod_v : sgCodingMap (seqShift^[n + 1] ω₁) = sgVertex i := by
    apply isInjectiveIFS_sgMap (ω₁ n)
    simpa [sgTupleMap_def] using hv.symm
  have hconst := sgCodingMap_eq_sgVertex_imp_const hcod_v
  refine ⟨n + 1, i, fun m hm ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa [seqShift_iterate, Nat.add_assoc, Nat.add_comm] using congr_fun hconst r

private def eventuallyConstSeq : Set (ℕ → Fin 3) :=
  ⋃ (n : ℕ) (k : Fin 3), {ω : ℕ → Fin 3 | ∀ m ≥ n, ω m = k}

private lemma countable_eventuallyConstSeq : eventuallyConstSeq.Countable := by
  refine Set.countable_iUnion fun n ↦ Set.countable_iUnion fun k ↦ ?_
  refine Set.Finite.countable (Set.Finite.of_injOn (f := fun (ω : ℕ → Fin 3) (j : Fin n) ↦ ω j.1)
    (fun _ _ ↦ Set.mem_univ _)
    (fun ω₁ hω₁ ω₂ hω₂ heq ↦ funext fun m ↦ ?_) (Set.toFinite _))
  by_cases hm : m < n
  · exact congr_fun heq ⟨m, hm⟩
  · exact (hω₁ m (not_lt.mp hm)).trans (hω₂ m (not_lt.mp hm)).symm

private lemma countable_sgCodingSubMap_preimage_singleton (x : sierpinskiGasket) :
    (sgCodingSubMap ⁻¹' {x}).Countable := by
  by_cases hempty : (sgCodingSubMap ⁻¹' {x}).Nonempty
  · rcases hempty with ⟨ω₀, hω₀⟩
    have hsub : sgCodingSubMap ⁻¹' {x} ⊆ {ω₀} ∪ eventuallyConstSeq := by
      intro ω hω
      by_cases heq : ω = ω₀
      · exact Or.inl heq
      · right
        have hcod : sgCodingMap ω = sgCodingMap ω₀ :=
          (congr_arg Subtype.val hω).trans (congr_arg Subtype.val hω₀).symm
        rcases sgCodingMap_eq_imp_eventually_const hcod heq with ⟨n, k, hk⟩
        exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, hk⟩⟩
    exact ((Set.countable_singleton ω₀).union countable_eventuallyConstSeq).mono hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hempty]
    exact Set.countable_empty

/-- The self-similar measure `sgSelfSimilarMeasure p` on `sierpinskiGasket` has no atoms. -/
instance nullSingletonClass_sgSelfSimilarMeasure (p : SGProbVec) :
    NullSingletonClass (sgSelfSimilarMeasure p) where
  measure_singleton x := by
    rw [sgSelfSimilarMeasure_def, Measure.map_apply measurable_sgCodingSubMap
      (measurableSet_singleton x)]
    exact (countable_sgCodingSubMap_preimage_singleton x).measure_zero _

/-- Every finite-level vertex set $V_N$ has $\nu_p$-measure zero. -/
theorem sgSelfSimilarMeasure_sgVertexSet (p : SGProbVec) (N : ℕ) :
    sgSelfSimilarMeasure p {x : sierpinskiGasket | x.1 ∈ sgVertexSet N} = 0 := by
  have hfin : ({x : sierpinskiGasket | x.1 ∈ sgVertexSet N}).Finite :=
    (finite_sgVertexSet N).preimage Subtype.val_injective.injOn
  exact hfin.countable.measure_zero _

/-- Distinct level-$N$ cells $L_{w_1}(SG)$ and $L_{w_2}(SG)$ ($w_1 \ne w_2$) intersect in a
set of $\nu_p$-measure zero. -/
theorem sgSelfSimilarMeasure_sgCell_inter_eq_zero (p : SGProbVec) {N : ℕ}
    {w₁ w₂ : Fin N → Fin 3} (hne : w₁ ≠ w₂) :
    sgSelfSimilarMeasure p {x : sierpinskiGasket | x.1 ∈ sgCell w₁ ∩ sgCell w₂} = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) (sgSelfSimilarMeasure_sgVertexSet p N)
  rw [Set.mem_ofPred_eq, sgCell_inter_sgCell_eq_of_ne hne] at hx
  rw [Set.mem_ofPred_eq, sgVertexSet_eq_iUnion_sgTupleMap]
  exact Set.mem_iUnion.mpr ⟨w₁, hx.1⟩

/-- Pushing `sgSelfSimilarMeasure p` forward to $\mathbb{R}^2$ produces a self-similar measure
in the sense of `Dynamics.IsSelfSimilarMeasure`. -/
theorem isSelfSimilarMeasure_sgAmbientMeasure (p : SGProbVec) :
    IsSelfSimilarMeasure sgMap sierpinskiGasket sgBoundarySet p.weights
      ((sgSelfSimilarMeasure p).map Subtype.val) := by
  have hprob : IsProbabilityMeasure ((sgSelfSimilarMeasure p).map Subtype.val) :=
    isProbabilityMeasure_of_map continuous_subtype_val.measurable
  have hfin_b : sgBoundarySet.Finite := Set.finite_range sgVertex
  refine ⟨hprob, ?_, ?_, p.pos, p.sum_eq_one, fun {s} hs ↦ ?_⟩
  · rw [Measure.map_apply continuous_subtype_val.measurable
      isCompact_sierpinskiGasket.isClosed.measurableSet.compl]
    have hemp : (Subtype.val : sierpinskiGasket → EuclideanSpace ℝ (Fin 2)) ⁻¹'
        sierpinskiGasketᶜ = ∅ := by
      ext x; simp
    rw [hemp, measure_empty]
  · rw [Measure.map_apply continuous_subtype_val.measurable hfin_b.measurableSet]
    exact (hfin_b.preimage Subtype.val_injective.injOn).countable.measure_zero _
  · rw [Measure.map_apply continuous_subtype_val.measurable hs]
    conv_lhs => rw [sgSelfSimilarMeasure_eq_sum p]
    simp only [measure_finset_sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.map_apply (sgSubMap (fun _ : Fin 1 ↦ i)).continuous.measurable
        (hs.preimage continuous_subtype_val.measurable),
      Measure.map_apply continuous_subtype_val.measurable
        (hs.preimage (continuous_sgMap i).measurable)]
    congr 2

/-- Restriction of `sgSelfSimilarMeasure p` to a level-$N$ cell $L_w(SG)$ equals
$p_w \, (L_w)_* \nu_p$. -/
theorem restrict_sgCellSet_sgSelfSimilarMeasure (p : SGProbVec) {N : ℕ} (w : Fin N → Fin 3) :
    (sgSelfSimilarMeasure p).restrict {x : sierpinskiGasket | x.1 ∈ sgCell w} =
      ENNReal.ofReal (sgWordWeight p w) • (sgSelfSimilarMeasure p).map (sgSubMap w) := by
  classical
  have hcell_meas : MeasurableSet {x : sierpinskiGasket | x.1 ∈ sgCell w} :=
    ((isCompact_sgCell w).isClosed.preimage continuous_subtype_val).measurableSet
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.restrict_apply hE, smul_apply, smul_eq_mul,
    Measure.map_apply (sgSubMap w).continuous.measurable hE]
  conv_lhs => rw [sgSelfSimilarMeasure_eq_sum_word p N]
  rw [measure_finset_sum_apply, Finset.sum_eq_single w]
  · rw [smul_apply, smul_eq_mul,
      Measure.map_apply (sgSubMap w).continuous.measurable (hE.inter hcell_meas)]
    have hpre : sgSubMap w ⁻¹' (E ∩ {x : sierpinskiGasket | x.1 ∈ sgCell w}) =
        sgSubMap w ⁻¹' E := by
      ext u
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _
      exact ⟨u.1, u.2, rfl⟩
    rw [hpre]
  · intro σ _ hσw
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (sgSubMap σ).continuous.measurable (hE.inter hcell_meas)]
    have hzero : sgSelfSimilarMeasure p
        (sgSubMap σ ⁻¹' (E ∩ {x : sierpinskiGasket | x.1 ∈ sgCell w})) = 0 := by
      refine measure_mono_null (fun u hu ↦ ?_) (sgSelfSimilarMeasure_sgVertexSet p N)
      have hmem : (sgSubMap σ u).1 ∈ sgCell σ ∩ sgCell w :=
        ⟨⟨u.1, u.2, rfl⟩, hu.2⟩
      rw [sgCell_inter_sgCell_eq_of_ne hσw] at hmem
      have hv : (sgSubMap σ u).1 ∈ sgVertexSet N := by
        rw [sgVertexSet_eq_iUnion_sgTupleMap]
        exact Set.mem_iUnion.mpr ⟨σ, hmem.1⟩
      rw [sgVertexSet_eq_iUnion_sgTupleMap] at hv
      rcases Set.mem_iUnion.mp hv with ⟨τ, ⟨_, ⟨i, rfl⟩, hτv⟩⟩
      have hu_bdry : u.1 ∈ sgBoundarySet := by
        by_cases hστ : σ = τ
        · subst hστ
          exact ⟨i, sgTupleMap_injective σ hτv⟩
        · have hmem' : (sgSubMap σ u).1 ∈ sgCell σ ∩ sgCell τ :=
            ⟨⟨u.1, u.2, rfl⟩, ⟨sgVertex i, sgVertex_mem_sierpinskiGasket i, hτv⟩⟩
          rw [sgCell_inter_sgCell_eq_of_ne hστ] at hmem'
          rcases hmem'.1 with ⟨_, ⟨j, rfl⟩, hj_eq⟩
          exact ⟨j, sgTupleMap_injective σ hj_eq⟩
      exact sgBoundarySet_subset_sgVertexSet N hu_bdry
    rw [hzero, mul_zero]
  · intro hw; exact (hw (Finset.mem_univ w)).elim

/-- Exact self-similar measure $\nu_p(L_w(SG)) = p_w$ of every level-$N$ cell. -/
theorem sgSelfSimilarMeasure_sgCell (p : SGProbVec) {N : ℕ} (w : Fin N → Fin 3) :
    sgSelfSimilarMeasure p {x : sierpinskiGasket | x.1 ∈ sgCell w} =
      ENNReal.ofReal (sgWordWeight p w) := by
  have h := congr_arg (fun μ : Measure sierpinskiGasket ↦ μ Set.univ)
    (restrict_sgCellSet_sgSelfSimilarMeasure p w)
  simp only [Measure.restrict_apply_univ, smul_apply, smul_eq_mul,
    Measure.map_apply (sgSubMap w).continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ, mul_one] at h
  exact h

/-- Strict positivity $\nu_p(L_w(SG)) > 0$ for every level-$N$ cell. -/
theorem sgSelfSimilarMeasure_sgCell_pos (p : SGProbVec) {N : ℕ} (w : Fin N → Fin 3) :
    0 < sgSelfSimilarMeasure p {x : sierpinskiGasket | x.1 ∈ sgCell w} := by
  rw [sgSelfSimilarMeasure_sgCell]
  exact ENNReal.ofReal_pos.mpr (sgWordWeight_pos p w)

end SelfSimilarityAndCellMeasures

section InfiniteDimensionalAndSingularity

/-- For every $1 \le q < \infty$, the Banach space $L^q(SG, \nu_p)$ is infinite-dimensional. -/
theorem not_finiteDimensional_Lp_sgSelfSimilarMeasure (p : SGProbVec)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤) :
    ¬ FiniteDimensional ℝ (Lp ℝ q (sgSelfSimilarMeasure p)) := by
  intro hfin
  set μ : Measure sierpinskiGasket := sgSelfSimilarMeasure p
  let d : ℕ := Module.finrank ℝ (Lp ℝ q μ)
  let n : ℕ := d + 1
  let U : (Fin n → Fin 3) → Set sierpinskiGasket := fun w ↦
    {x : sierpinskiGasket | x.1 ∈ sgCell w} \ {x : sierpinskiGasket | x.1 ∈ sgVertexSet n}
  have hU_meas : ∀ w : Fin n → Fin 3, MeasurableSet (U w) := fun w ↦
    (((isCompact_sgCell w).isClosed.preimage continuous_subtype_val).measurableSet).diff
      (((finite_sgVertexSet n).isClosed.preimage continuous_subtype_val).measurableSet)
  have hU_pos : ∀ w : Fin n → Fin 3, 0 < μ (U w) := by
    intro w
    have hdiff : μ (U w) = μ {x : sierpinskiGasket | x.1 ∈ sgCell w} :=
      measure_sdiff_null (sgSelfSimilarMeasure_sgVertexSet p n)
    rw [hdiff]
    exact sgSelfSimilarMeasure_sgCell_pos p w
  have hU_disj : Pairwise fun w₁ w₂ ↦ Disjoint (U w₁) (U w₂) := by
    intro w₁ w₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hx₁.2
    rw [Set.mem_ofPred_eq, sgVertexSet_eq_iUnion_sgTupleMap]
    have hinter : x.1 ∈ sgCell w₁ ∩ sgCell w₂ := ⟨hx₁.1, hx₂.1⟩
    rw [sgCell_inter_sgCell_eq_of_ne hne] at hinter
    exact Set.mem_iUnion.mpr ⟨w₁, hinter.1⟩
  let e : (Fin n → Fin 3) → Lp ℝ q μ := fun w ↦
    indicatorConstLp q (hU_meas w) (measure_ne_top μ (U w)) (1 : ℝ)
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have he_norm_pos : ∀ w : Fin n → Fin 3, 0 < ‖e w‖ := fun w ↦ by
    rw [norm_indicatorConstLp hq0 hq, norm_one, one_mul]
    exact Real.rpow_pos_of_pos
      (ENNReal.toReal_pos (hU_pos w).ne' (measure_ne_top μ (U w))) _
  have hlin : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc w₀
    have _ := he_norm_pos w₀
    have hae_sum : ∀ᵐ x ∂μ, (∑ w : Fin n → Fin 3, c w • e w) x = 0 := by
      rw [hc]
      exact (Lp.coeFn_zero ℝ q μ : (0 : Lp ℝ q μ) =ᵐ[μ] 0)
    have hae_fin : ∀ᵐ x ∂μ, ∑ w : Fin n → Fin 3, c w * (U w).indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
      have hae_each : ∀ w : Fin n → Fin 3, ∀ᵐ x ∂μ,
          (c w • e w) x = c w * (U w).indicator (fun _ ↦ (1 : ℝ)) x := by
        intro w
        filter_upwards [Lp.coeFn_smul (c w) (e w),
          (indicatorConstLp_coeFn : (e w : sierpinskiGasket → ℝ) =ᵐ[μ]
            (U w).indicator (fun _ ↦ (1 : ℝ)))] with x hx1 hx2
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
      have hae_sum_fn : ∀ᵐ x ∂μ,
          (∑ w : Fin n → Fin 3, c w • e w) x = ∑ w : Fin n → Fin 3, (c w • e w) x := by
        let S : Finset (Fin n → Fin 3) := Finset.univ
        change ∀ᵐ x ∂μ, (∑ w ∈ S, c w • e w) x = ∑ w ∈ S, (c w • e w) x
        induction S using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty]
          exact (Lp.coeFn_zero ℝ q μ : (0 : Lp ℝ q μ) =ᵐ[μ] 0)
        | @insert a s ha ih =>
          filter_upwards [Lp.coeFn_add (c a • e a) (∑ w ∈ s, c w • e w), ih] with x hx1 hx2
          rw [Finset.sum_insert ha, hx1, Pi.add_apply, hx2, Finset.sum_insert ha]
      filter_upwards [hae_sum, hae_sum_fn, ae_all_iff.mpr hae_each] with x hx1 hx2 hx3
      calc ∑ w : Fin n → Fin 3, c w * (U w).indicator (fun _ ↦ (1 : ℝ)) x
          = ∑ w : Fin n → Fin 3, (c w • e w) x := Finset.sum_congr rfl fun w _ ↦ (hx3 w).symm
        _ = 0 := by rw [← hx2, hx1]
    have hex_pt : ∃ x ∈ U w₀,
        ∑ w : Fin n → Fin 3, c w * (U w).indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
      by_contra hnone
      push Not at hnone
      have hsub : U w₀ ⊆ {x | ∑ w : Fin n → Fin 3, c w * (U w).indicator (fun _ ↦ (1 : ℝ)) x ≠ 0} :=
        fun x hx ↦ hnone x hx
      have hnull : μ (U w₀) = 0 := measure_mono_null hsub (ae_iff.mp hae_fin)
      exact (hU_pos w₀).ne' hnull
    rcases hex_pt with ⟨x, hx0, hxeq⟩
    rw [Finset.sum_eq_single w₀] at hxeq
    · simpa [Set.indicator_of_mem hx0] using hxeq
    · intro w _ hww₀
      have hnot : x ∉ U w := Set.disjoint_left.mp (hU_disj hww₀.symm) hx0
      simp [Set.indicator_of_notMem hnot]
    · intro hw₀; exact (hw₀ (Finset.mem_univ w₀)).elim
  have hcard_le : Fintype.card (Fin n → Fin 3) ≤ Module.finrank ℝ (Lp ℝ q μ) :=
    hlin.fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard_le
  have hlt : d < 3 ^ n := by
    have hd_lt : d < n := Nat.lt_succ_self d
    have hn_le : n ≤ 3 ^ n := by
      induction n with
      | zero => norm_num
      | succ k ih =>
        calc k + 1 ≤ 3 ^ k + 1 := Nat.add_le_add_right ih 1
          _ ≤ 3 ^ k * 3 := by
              have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
              omega
          _ = 3 ^ (k + 1) := (pow_succ 3 k).symm
    exact hd_lt.trans_le hn_le
  omega

private noncomputable def sgCellSelector (n : ℕ) (x : sierpinskiGasket) : Fin n → Fin 3 := by
  classical
  let F : Finset (Fin n → Fin 3) := Finset.univ.filter fun w ↦ x.1 ∈ sgCell w
  have hF : F.Nonempty := by
    rcases mem_iUnion.mp ((sierpinskiGasket_eq_iUnion_sgCell n).subset x.2) with ⟨w, hw⟩
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  exact (Finset.image (fun w : F ↦ (Fintype.equivFin (Fin n → Fin 3)) w.1) F.attach).min'
    (by simp [hF]) |> (Fintype.equivFin (Fin n → Fin 3)).symm

private lemma sgCellSelector_mem (n : ℕ) (x : sierpinskiGasket) :
    x.1 ∈ sgCell (sgCellSelector n x) := by
  classical
  let F : Finset (Fin n → Fin 3) := Finset.univ.filter fun w ↦ x.1 ∈ sgCell w
  have hF : F.Nonempty := by
    rcases mem_iUnion.mp ((sierpinskiGasket_eq_iUnion_sgCell n).subset x.2) with ⟨w, hw⟩
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  have hmem_img := Finset.min'_mem
    (Finset.image (fun w : F ↦ (Fintype.equivFin (Fin n → Fin 3)) w.1) F.attach) (by simp [hF])
  rcases Finset.mem_image.mp hmem_img with ⟨⟨w, hw⟩, _, hweq⟩
  simp only at hweq
  have hsel : sgCellSelector n x = w := by
    change (Fintype.equivFin (Fin n → Fin 3)).symm
      ((Finset.image (fun u : F ↦ (Fintype.equivFin (Fin n → Fin 3)) u.1) F.attach).min'
        (by simp [hF])) = w
    rw [← hweq, Equiv.symm_apply_apply]
  rw [hsel]
  exact (Finset.mem_filter.mp hw).2

private lemma measurable_sgCellSelector (n : ℕ) : Measurable (sgCellSelector n) := by
  classical
  refine measurable_to_countable fun x₀ ↦ ?_
  let w : Fin n → Fin 3 := sgCellSelector n x₀
  change MeasurableSet (sgCellSelector n ⁻¹' {w})
  have hmeas_cell : ∀ u : Fin n → Fin 3, MeasurableSet {x : sierpinskiGasket | x.1 ∈ sgCell u} :=
    fun u ↦ ((isCompact_sgCell u).isClosed.preimage continuous_subtype_val).measurableSet
  let e := Fintype.equivFin (Fin n → Fin 3)
  have heq : sgCellSelector n ⁻¹' {w} =
      {x : sierpinskiGasket | x.1 ∈ sgCell w} \
        (⋃ (u : Fin n → Fin 3) (_ : e u < e w), {x : sierpinskiGasket | x.1 ∈ sgCell u}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_iUnion, exists_prop, not_exists, not_and]
    let F : Finset (Fin n → Fin 3) := Finset.univ.filter fun u ↦ x.1 ∈ sgCell u
    have hF : F.Nonempty := by
      rcases mem_iUnion.mp ((sierpinskiGasket_eq_iUnion_sgCell n).subset x.2) with ⟨u, hu⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    let S := Finset.image (fun u : F ↦ e u.1) F.attach
    have hS : S.Nonempty := by simp [S, hF]
    constructor
    · intro hxw_eq
      refine ⟨hxw_eq ▸ sgCellSelector_mem n x, fun u hlt hxu ↦ ?_⟩
      have huS : e u ∈ S := Finset.mem_image.mpr
        ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hxu⟩⟩, Finset.mem_attach _ _, rfl⟩
      have hmin : S.min' hS ≤ e u := Finset.min'_le S (e u) huS
      have hsel : e (sgCellSelector n x) = S.min' hS := by
        dsimp [sgCellSelector, S, F, e]
        exact Equiv.apply_symm_apply _ _
      rw [← hxw_eq, hsel] at hlt
      exact (not_lt.mpr hmin) hlt
    · rintro ⟨hxw, hnone⟩
      have hwS : e w ∈ S := Finset.mem_image.mpr
        ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hxw⟩⟩, Finset.mem_attach _ _, rfl⟩
      have hle1 : S.min' hS ≤ e w := Finset.min'_le S (e w) hwS
      have hle2 : e w ≤ S.min' hS := by
        rcases Finset.mem_image.mp (Finset.min'_mem S hS) with ⟨⟨u, hu⟩, _, hueq⟩
        rw [← hueq]
        by_contra hlt
        exact hnone u (not_le.mp hlt) (Finset.mem_filter.mp hu).2
      have heq_min : S.min' hS = e w := le_antisymm hle1 hle2
      dsimp [sgCellSelector, S, F, e]
      rw [heq_min, Equiv.symm_apply_apply]
  rw [heq]
  exact (hmeas_cell w).diff
    (MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun _ ↦ hmeas_cell u)

private lemma sgTupleMap_prefix_codingMap (m : ℕ) (τ : ℕ → Fin 3) :
    sgTupleMap (fun j : Fin m ↦ τ j.1) (sgCodingMap (seqShift^[m] τ)) = sgCodingMap τ := by
  induction m generalizing τ with
  | zero => simp [sgTupleMap_def]
  | succ m ihm =>
    have hcons : List.ofFn (fun j : Fin (m + 1) ↦ τ j.1) =
        τ 0 :: List.ofFn (fun j : Fin m ↦ (seqShift τ) j.1) := by
      rw [List.ofFn_succ]; rfl
    rw [sgTupleMap_def, hcons, wordMap_cons, Function.comp_apply, ← sgTupleMap_def,
      show seqShift^[m + 1] τ = seqShift^[m] (seqShift τ) from Function.iterate_succ_apply _ _ _,
      ihm (seqShift τ), ← sgCodingMap_seqPrepend, seqPrepend_zero_seqShift]

private lemma sgCellSelector_sgCodingSubMap_of_notMem {ω : ℕ → Fin 3}
    (hω : ω ∉ eventuallyConstSeq) (n : ℕ) (k : Fin n) :
    sgCellSelector n (sgCodingSubMap ω) k = ω k.1 := by
  have hmem1 : (sgCodingSubMap ω).1 ∈ sgCell (sgCellSelector n (sgCodingSubMap ω)) :=
    sgCellSelector_mem n (sgCodingSubMap ω)
  have hmem2 : (sgCodingSubMap ω).1 ∈ sgCell (fun j : Fin n ↦ ω j.1) :=
    ⟨sgCodingMap (seqShift^[n] ω), isCodingMap_sgCodingMap.mem_attractor _,
      sgTupleMap_prefix_codingMap n ω⟩
  have hweq : sgCellSelector n (sgCodingSubMap ω) = fun j : Fin n ↦ ω j.1 := by
    by_contra hne
    have hinter : (sgCodingSubMap ω).1 ∈
        sgCell (sgCellSelector n (sgCodingSubMap ω)) ∩ sgCell (fun j : Fin n ↦ ω j.1) :=
      ⟨hmem1, hmem2⟩
    rw [sgCell_inter_sgCell_eq_of_ne hne] at hinter
    rcases hinter.2 with ⟨_, ⟨i, rfl⟩, hi⟩
    have hcod_i : sgCodingMap (seqShift^[n] ω) = sgVertex i :=
      sgTupleMap_injective (fun j : Fin n ↦ ω j.1)
        ((sgTupleMap_prefix_codingMap n ω).trans hi.symm)
    have hconst := sgCodingMap_eq_sgVertex_imp_const hcod_i
    apply hω
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨i, fun m hm ↦ ?_⟩⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    simpa [seqShift_iterate, Nat.add_assoc, Nat.add_comm] using congr_fun hconst r
  exact congr_fun hweq k

private lemma measurableSet_tendsto_real {α : Type*} [MeasurableSpace α]
    (f : ℕ → α → ℝ) (hf : ∀ n, Measurable (f n)) (c : ℝ) :
    MeasurableSet {x : α | Filter.Tendsto (fun n ↦ f n x) Filter.atTop (𝓝 c)} := by
  have heq : {x : α | Filter.Tendsto (fun n ↦ f n x) Filter.atTop (𝓝 c)} =
      ⋂ (k : ℕ), ⋃ (N : ℕ), ⋂ (n : ℕ) (_ : N ≤ n),
        {x : α | |f n x - c| < ((k : ℝ) + 1)⁻¹} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    rw [Metric.tendsto_atTop]
    constructor
    · intro h k
      rcases h ((k : ℝ) + 1)⁻¹ (by positivity) with ⟨N, hN⟩
      exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
    · intro h ε hε
      rcases exists_nat_one_div_lt hε with ⟨k, hk⟩
      rcases h k with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      exact (hN n hn).trans (by simpa [one_div] using hk)
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_lt (continuous_norm.measurable.comp ((hf n).sub_const c)) measurable_const

private lemma exists_singular_set_of_ne {p p' : SGProbVec} (hne : p ≠ p') :
    ∃ A : Set sierpinskiGasket, MeasurableSet A ∧
      sgSelfSimilarMeasure p Aᶜ = 0 ∧ sgSelfSimilarMeasure p' A = 0 := by
  have hex_i : ∃ i : Fin 3, p.weights i ≠ p'.weights i := by
    by_contra hall
    push Not at hall
    exact hne (SGProbVec.ext (funext hall))
  rcases hex_i with ⟨i₀, hi₀⟩
  let ind₀ : Fin 3 → ℝ := ({i₀} : Set (Fin 3)).indicator (fun _ ↦ (1 : ℝ))
  have hind₀_meas : Measurable ind₀ :=
    measurable_const.indicator (measurableSet_singleton i₀)
  have hint_step : ∀ q : SGProbVec, Integrable ind₀ (sgStepMeasure q) := fun _ ↦
    Integrable.of_finite
  have hint_eq : ∀ q : SGProbVec, ∫ y, ind₀ y ∂(sgStepMeasure q) = q.weights i₀ := by
    intro q
    rw [integral_fintype (hint_step q), Finset.sum_eq_single i₀]
    · simp [ind₀, Measure.real, ENNReal.toReal_ofReal (q.nonneg i₀)]
    · intro j _ hji; simp [ind₀, hji]
    · intro hi; exact (hi (Finset.mem_univ i₀)).elim
  let A : Set sierpinskiGasket := {x | Filter.Tendsto
    (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
      if hk : k < n then ind₀ (sgCellSelector n x ⟨k, hk⟩) else 0)
    Filter.atTop (𝓝 (p.weights i₀))}
  have hA_meas : MeasurableSet A := by
    refine measurableSet_tendsto_real _ (fun n ↦ ?_) (p.weights i₀)
    have hsum_meas : Measurable (fun x : sierpinskiGasket ↦ ∑ k ∈ Finset.range n,
        if hk : k < n then ind₀ (sgCellSelector n x ⟨k, hk⟩) else 0) :=
      Finset.measurable_sum (Finset.range n) fun k _ ↦ by
        by_cases hk : k < n
        · simp only [hk, ↓reduceDIte]
          exact hind₀_meas.comp
            ((measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp (measurable_sgCellSelector n))
        · simp only [hk, ↓reduceDIte]; exact measurable_const
    exact hsum_meas.const_smul (n : ℝ)⁻¹
  let E_seq : SGProbVec → Set (ℕ → Fin 3) := fun q ↦ {ω | Filter.Tendsto
    (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ind₀ (ω k))
    Filter.atTop (𝓝 (q.weights i₀))}
  have hE_ae : ∀ q : SGProbVec, ∀ᵐ ω ∂(sgBernoulliMeasure q), ω ∈ E_seq q := by
    intro q
    have hsl := TauCeti.Probability.strong_law_ae_infinitePi (sgStepMeasure q) (hint_step q)
    rw [hint_eq q] at hsl
    exact hsl
  have h_ae_eq : ∀ q : SGProbVec,
      sgSelfSimilarMeasure q A = sgBernoulliMeasure q (E_seq p) := by
    intro q
    rw [sgSelfSimilarMeasure_def, Measure.map_apply measurable_sgCodingSubMap hA_meas]
    have hnull_ec : sgBernoulliMeasure q eventuallyConstSeq = 0 :=
      countable_eventuallyConstSeq.measure_zero _
    have h1 : sgBernoulliMeasure q (sgCodingSubMap ⁻¹' A) =
        sgBernoulliMeasure q ((sgCodingSubMap ⁻¹' A) \ eventuallyConstSeq) :=
      (measure_sdiff_null hnull_ec).symm
    have h2 : sgBernoulliMeasure q (E_seq p) =
        sgBernoulliMeasure q (E_seq p \ eventuallyConstSeq) :=
      (measure_sdiff_null hnull_ec).symm
    rw [h1, h2]
    congr 1
    ext ω
    simp only [Set.mem_sdiff, Set.mem_preimage, A, E_seq, Set.mem_ofPred_eq, and_congr_left_iff]
    intro hω_not
    have hfun : (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
          if hk : k < n then ind₀ (sgCellSelector n (sgCodingSubMap ω) ⟨k, hk⟩) else 0) =
        (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ind₀ (ω k)) := by
      funext n
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      simp only [hkn, ↓reduceDIte, sgCellSelector_sgCodingSubMap_of_notMem hω_not n ⟨k, hkn⟩]
    rw [hfun]
  have hA_p : sgSelfSimilarMeasure p A = 1 := by
    rw [h_ae_eq p]
    exact prob_compl_eq_zero_iff (by
      have hm := TauCeti.Probability.measurableSet_tendsto_average_integral
        (α := Fin 3) (E := ℝ) hind₀_meas
      have hprod : Measurable (fun ω : ℕ → Fin 3 ↦
          ((⟨sgStepMeasure p, inferInstance⟩ : {μ : Measure (Fin 3) // IsProbabilityMeasure μ}),
            ω)) :=
        measurable_const.prodMk measurable_id
      have hpre : (fun ω : ℕ → Fin 3 ↦
          ((⟨sgStepMeasure p, inferInstance⟩ : {μ : Measure (Fin 3) // IsProbabilityMeasure μ}),
            ω)) ⁻¹'
          {z : {μ : Measure (Fin 3) // IsProbabilityMeasure μ} × (ℕ → Fin 3) | Filter.Tendsto
            (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ind₀ (z.2 i))
            Filter.atTop (𝓝 (∫ y, ind₀ y ∂(z.1 : Measure (Fin 3))))} = E_seq p := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_seq, hint_eq p]
      rw [← hpre]; exact hm.preimage hprod) |>.mp (ae_iff.mp (hE_ae p))
  have hAc_p : sgSelfSimilarMeasure p Aᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hA_meas]
    exact hA_p
  have hA_p' : sgSelfSimilarMeasure p' A = 0 := by
    rw [h_ae_eq p']
    have hdisj : Disjoint (E_seq p) (E_seq p') := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hi₀ (tendsto_nhds_unique h1 h2)
    exact measure_mono_null
      (show E_seq p ⊆ {ω | ω ∉ E_seq p'} from fun _ hω hω' ↦ Set.disjoint_left.mp hdisj hω hω')
      (ae_iff.mp (hE_ae p'))
  exact ⟨A, hA_meas, hAc_p, hA_p'⟩

/-- Mutual singularity $\nu_p \perp \nu_{p'}$ of the self-similar Borel probability measures
associated with any two distinct probability weight vectors $p \ne p'$. -/
theorem mutuallySingular_sgSelfSimilarMeasure {p p' : SGProbVec} (hne : p ≠ p') :
    Measure.MutuallySingular (sgSelfSimilarMeasure p) (sgSelfSimilarMeasure p') := by
  rcases exists_singular_set_of_ne hne with ⟨A, hA_meas, hAc_p, hA_p'⟩
  exact ⟨Aᶜ, hA_meas.compl, hAc_p, by simpa using hA_p'⟩

/-- Distinct probability weight vectors $p \ne p'$ induce distinct self-similar measures
$\nu_p \ne \nu_{p'}$ on `sierpinskiGasket`. -/
theorem sgSelfSimilarMeasure_ne_of_ne {p p' : SGProbVec} (hne : p ≠ p') :
    sgSelfSimilarMeasure p ≠ sgSelfSimilarMeasure p' := by
  intro heq
  rcases exists_singular_set_of_ne hne with ⟨A, hA_meas, hAc_p, hA_p'⟩
  have h1 : sgSelfSimilarMeasure p A = 1 := by
    have h := measure_add_measure_compl (μ := sgSelfSimilarMeasure p) hA_meas
    rw [hAc_p, add_zero, measure_univ] at h
    exact h
  rw [heq, hA_p'] at h1
  exact zero_ne_one h1

private lemma list_ofFn_snoc {α : Type*} {n : ℕ} (u : Fin n → α) (a : α) :
    List.ofFn (Fin.snoc u a) = List.ofFn u ++ [a] := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
  have hi' : i < n + 1 := by simpa using h1
  by_cases hi : i < n
  · simp only [hi, ↓reduceDIte]
    have hcast : (⟨i, hi'⟩ : Fin (n + 1)) = (⟨i, hi⟩ : Fin n).castSucc := rfl
    rw [hcast, Fin.snoc_castSucc]
  · simp only [hi, ↓reduceDIte]
    have hni : i = n := by omega
    subst hni
    have hlast : (⟨i, hi'⟩ : Fin (i + 1)) = Fin.last i := rfl
    rw [hlast, Fin.snoc_last]

private lemma exists_split_pos_measure (p : SGProbVec) {E : Set sierpinskiGasket}
    (hE_meas : MeasurableSet E) (hE_pos : 0 < sgSelfSimilarMeasure p E) :
    ∃ E₁ ⊆ E, MeasurableSet E₁ ∧
      0 < sgSelfSimilarMeasure p E₁ ∧ 0 < sgSelfSimilarMeasure p (E \ E₁) := by
  set μ := sgSelfSimilarMeasure p
  by_contra hno
  push Not at hno
  have hdich : ∀ F : Set sierpinskiGasket, MeasurableSet F →
      μ (E ∩ F) = 0 ∨ μ (E ∩ F) = μ E := by
    intro F hF
    by_cases h0 : μ (E ∩ F) = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < μ (E ∩ F) := pos_iff_ne_zero.mpr h0
      have hdiff0 : μ (E \ (E ∩ F)) = 0 :=
        nonpos_iff_eq_zero.mp (hno (E ∩ F) Set.inter_subset_left (hE_meas.inter hF) hpos)
      have hunion : E = (E ∩ F) ∪ (E \ (E ∩ F)) := by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
      have hdisj_ef : Disjoint (E ∩ F) (E \ (E ∩ F)) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1
      conv_rhs => rw [hunion]
      rw [measure_union hdisj_ef (hE_meas.diff (hE_meas.inter hF)), hdiff0, add_zero]
  have hcell_meas : ∀ (n : ℕ) (w : Fin n → Fin 3),
      MeasurableSet {x : sierpinskiGasket | x.1 ∈ sgCell w} := fun n w ↦
    ((isCompact_sgCell w).isClosed.preimage continuous_subtype_val).measurableSet
  have hstep : ∀ (n : ℕ) (u : Fin n → Fin 3),
      μ (E ∩ {x : sierpinskiGasket | x.1 ∈ sgCell u}) = μ E →
      ∃ i : Fin 3, μ (E ∩ {x : sierpinskiGasket | x.1 ∈ sgCell (Fin.snoc u i)}) = μ E := by
    intro n u hu
    have hcov : {x : sierpinskiGasket | x.1 ∈ sgCell u} ⊆
        ⋃ i : Fin 3, {x : sierpinskiGasket | x.1 ∈ sgCell (Fin.snoc u i)} := by
      rintro x ⟨y, hy, hyx⟩
      rcases mem_iUnion.mp (sierpinskiGasket_eq_iUnion.subset hy) with ⟨i, z, hz, rfl⟩
      refine Set.mem_iUnion.mpr ⟨i, z, hz, ?_⟩
      rw [sgTupleMap_def, list_ofFn_snoc, wordMap_append, Function.comp_apply, wordMap_singleton]
      exact hyx
    have hsum_pos : 0 < ∑ i : Fin 3,
        μ (E ∩ {x : sierpinskiGasket | x.1 ∈ sgCell (Fin.snoc u i)}) := by
      refine hE_pos.trans_le ?_
      rw [← hu]
      refine (measure_mono (Set.inter_subset_inter_right E hcov)).trans ?_
      rw [Set.inter_iUnion]
      exact (measure_iUnion_le (μ := μ)
        (fun i : Fin 3 ↦ E ∩ {x : sierpinskiGasket | x.1 ∈ sgCell (Fin.snoc u i)})).trans_eq
        (tsum_fintype _)
    have hex_i : ∃ i : Fin 3,
        μ (E ∩ {x : sierpinskiGasket | x.1 ∈ sgCell (Fin.snoc u i)}) ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hsum_pos
    rcases hex_i with ⟨i, hi⟩
    exact ⟨i, (hdich _ (hcell_meas (n + 1) (Fin.snoc u i))).resolve_left hi⟩
  let buildWord : (n : ℕ) → {u : Fin n → Fin 3 //
      μ (E ∩ {x : sierpinskiGasket | x.1 ∈ sgCell u}) = μ E} :=
    Nat.rec
      ⟨Fin.elim0, by
        have huniv :
            {x : sierpinskiGasket | x.1 ∈ sgCell (Fin.elim0 : Fin 0 → Fin 3)} = Set.univ := by
          ext x; simp [sgCell_def, sgTupleMap_def]
        rw [huniv, Set.inter_univ]⟩
      fun n prev ↦
        let hi := hstep n prev.1 prev.2
        ⟨Fin.snoc prev.1 (Classical.choose hi), Classical.choose_spec hi⟩
  have hbuild_compat : ∀ (n : ℕ) (k : Fin n),
      (buildWord (n + 1)).1 k.castSucc = (buildWord n).1 k := fun n k ↦ by
    dsimp only [buildWord]
    exact Fin.snoc_castSucc _ _ _
  let ω : ℕ → Fin 3 := fun n ↦ (buildWord (n + 1)).1 (Fin.last n)
  have hω_prefix : ∀ n : ℕ, (fun k : Fin n ↦ ω k.1) = (buildWord n).1 := by
    intro n
    induction n with
    | zero => funext k; exact Fin.elim0 k
    | succ n ih =>
      funext k
      refine Fin.lastCases ?_ ?_ k
      · rfl
      · intro j
        simp only [Fin.val_castSucc]
        exact (congr_fun ih j).trans (hbuild_compat n j).symm
  let x₀ : sierpinskiGasket := sgCodingSubMap ω
  have hx₀_cell : ∀ n : ℕ, x₀ ∈ {x : sierpinskiGasket | x.1 ∈ sgCell (buildWord n).1} := by
    intro n
    rw [← hω_prefix n]
    exact ⟨sgCodingMap (seqShift^[n] ω), isCodingMap_sgCodingMap.mem_attractor _,
      sgTupleMap_prefix_codingMap n ω⟩
  have hx₀_ge : ∀ n : ℕ, μ E ≤ μ {x : sierpinskiGasket | x.1 ∈ sgCell (buildWord n).1} :=
    fun n ↦ by
      calc μ E = μ (E ∩ {x : sierpinskiGasket | x.1 ∈ sgCell (buildWord n).1}) :=
            (buildWord n).2.symm
        _ ≤ μ {x : sierpinskiGasket | x.1 ∈ sgCell (buildWord n).1} :=
            measure_mono Set.inter_subset_right
  have hinter_sub : (⋂ n : ℕ, {x : sierpinskiGasket | x.1 ∈ sgCell (buildWord n).1}) ⊆ {x₀} := by
    intro x hx
    rw [Set.mem_singleton_iff]
    ext1
    refine dist_le_zero.mp ?_
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) * Metric.diam sierpinskiGasket) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (Metric.diam sierpinskiGasket)
    refine ge_of_tendsto' htend fun n ↦ ?_
    have hx_n : x.1 ∈ sgCell (buildWord n).1 := Set.mem_iInter.mp hx n
    have hx₀_n : x₀.1 ∈ sgCell (buildWord n).1 := hx₀_cell n
    have hdiam := diam_ifsCell_le isHyperbolicIFSWith_sgMap isCompact_sierpinskiGasket.isBounded
      (List.ofFn (buildWord n).1)
    simp only [← sgCell_eq_ifsCell, List.length_ofFn, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat] at hdiam
    exact (Metric.dist_le_diam_of_mem (isCompact_sgCell (buildWord n).1).isBounded hx_n hx₀_n).trans
      hdiam
  have htend_meas : Filter.Tendsto
      (fun n : ℕ ↦ μ {x : sierpinskiGasket | x.1 ∈ sgCell (buildWord n).1})
      Filter.atTop (𝓝 (μ (⋂ n : ℕ, {x : sierpinskiGasket | x.1 ∈ sgCell (buildWord n).1}))) := by
    refine tendsto_measure_iInter_atTop
      (fun n ↦ (hcell_meas n (buildWord n).1).nullMeasurableSet)
      (antitone_nat_of_succ_le fun n x hx ↦ ?_)
      ⟨0, measure_ne_top μ _⟩
    rw [← hω_prefix (n + 1)] at hx
    rw [← hω_prefix n]
    rcases hx with ⟨y, hy, hyx⟩
    refine ⟨sgMap (ω n) y, sgMap_mem_sierpinskiGasket (ω n) hy, ?_⟩
    have hsnoc_eq : (fun k : Fin (n + 1) ↦ ω k.1) = Fin.snoc (fun k : Fin n ↦ ω k.1) (ω n) := by
      ext k
      refine Fin.lastCases ?_ ?_ k
      · simp
      · intro j
        simp [Fin.snoc_castSucc]
    rw [sgTupleMap_def, hsnoc_eq, list_ofFn_snoc, wordMap_append, Function.comp_apply,
      wordMap_singleton] at hyx
    exact hyx
  have hle_sing : μ E ≤ μ {x₀} :=
    (ge_of_tendsto' htend_meas hx₀_ge).trans (measure_mono hinter_sub)
  have hzero_sing : μ {x₀} = (sgSelfSimilarMeasure p) {x₀} := rfl
  rw [hzero_sing, NullSingletonClass.measure_singleton] at hle_sing
  exact hE_pos.not_ge hle_sing

private lemma exists_pairwise_disjoint_sub_pos (p : SGProbVec) {A : Set sierpinskiGasket}
    (hA_meas : MeasurableSet A) (hA_pos : 0 < sgSelfSimilarMeasure p A) :
    ∃ B : ℕ → Set sierpinskiGasket,
      (∀ n : ℕ, B n ⊆ A) ∧
      (∀ n : ℕ, MeasurableSet (B n)) ∧
      (∀ n : ℕ, 0 < sgSelfSimilarMeasure p (B n)) ∧
      Pairwise fun m n ↦ Disjoint (B m) (B n) := by
  set μ := sgSelfSimilarMeasure p
  let seq : (n : ℕ) → {P : Set sierpinskiGasket × Set sierpinskiGasket //
      P.1 ⊆ A ∧ P.2 ⊆ A ∧ Disjoint P.1 P.2 ∧
      MeasurableSet P.1 ∧ MeasurableSet P.2 ∧ 0 < μ P.1 ∧ 0 < μ P.2} :=
    Nat.rec
      (let h0 := exists_split_pos_measure p hA_meas hA_pos
       ⟨(Classical.choose h0, A \ Classical.choose h0),
         (Classical.choose_spec h0).1,
         Set.sdiff_subset,
         Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1,
         (Classical.choose_spec h0).2.1,
         hA_meas.diff (Classical.choose_spec h0).2.1,
         (Classical.choose_spec h0).2.2.1,
         (Classical.choose_spec h0).2.2.2⟩)
      fun _ prev ↦
        let hn := exists_split_pos_measure p prev.2.2.2.2.2.1 prev.2.2.2.2.2.2.2
        ⟨(Classical.choose hn, prev.1.2 \ Classical.choose hn),
          (Classical.choose_spec hn).1.trans prev.2.2.1,
          Set.sdiff_subset.trans prev.2.2.1,
          Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1,
          (Classical.choose_spec hn).2.1,
          prev.2.2.2.2.2.1.diff (Classical.choose_spec hn).2.1,
          (Classical.choose_spec hn).2.2.1,
          (Classical.choose_spec hn).2.2.2⟩
  have hrem_anti : ∀ {m n : ℕ}, m ≤ n → (seq n).1.2 ⊆ (seq m).1.2 := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact Set.sdiff_subset.trans ih
  have hsub_rem : ∀ n : ℕ, (seq (n + 1)).1.1 ⊆ (seq n).1.2 := fun n ↦
    (Classical.choose_spec
      (exists_split_pos_measure p (seq n).2.2.2.2.2.1 (seq n).2.2.2.2.2.2.2)).1
  refine ⟨fun n ↦ (seq n).1.1, fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2.2.2.1,
    fun n ↦ (seq n).2.2.2.2.2.2.1, fun m n hmn ↦ ?_⟩
  wlog hlt : m < n generalizing m n
  · exact (this n m hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  have hsub_m : (seq n).1.1 ⊆ (seq m).1.2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact (hsub_rem (m + k)).trans (hrem_anti (Nat.le_add_right m k))
  exact (seq m).2.2.2.1.mono_right hsub_m

private lemma exists_memLp_and_not_memLp_one_dir {p p' : SGProbVec} (hne : p ≠ p')
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤) :
    ∃ g : sierpinskiGasket → ℝ, Measurable g ∧
      MemLp g q (sgSelfSimilarMeasure p') ∧ ¬ MemLp g q (sgSelfSimilarMeasure p) := by
  set μ := sgSelfSimilarMeasure p
  set μ' := sgSelfSimilarMeasure p'
  rcases exists_singular_set_of_ne hne with ⟨A, hA_meas, hAc_p, hA_p'⟩
  have hA_pos : 0 < μ A := by
    have hadd := measure_add_measure_compl (μ := μ) hA_meas
    rw [hAc_p, add_zero, measure_univ] at hadd
    rw [hadd]
    exact zero_lt_one
  rcases exists_pairwise_disjoint_sub_pos p hA_meas hA_pos with
    ⟨B, hBA, hB_meas, hB_pos, hB_disj⟩
  have hq_pos : 0 < q.toReal :=
    ENNReal.toReal_pos ((zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne') hq
  let c : ℕ → ℝ := fun n ↦ (μ.real (B n)) ^ (-(1 / q.toReal))
  have hc_nonneg : ∀ n : ℕ, 0 ≤ c n := fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
  let g : sierpinskiGasket → ℝ := fun x ↦
    (∑' n : ℕ, (B n).indicator (fun _ ↦ ENNReal.ofReal (c n)) x).toReal
  have hg_meas : Measurable g :=
    (Measurable.tsum fun n ↦ measurable_const.indicator (hB_meas n)).ennreal_toReal
  have hg_on_B : ∀ (m : ℕ) {x : sierpinskiGasket}, x ∈ B m → g x = c m := by
    intro m x hxm
    dsimp [g]
    rw [tsum_eq_single m]
    · rw [Set.indicator_of_mem hxm, ENNReal.toReal_ofReal (hc_nonneg m)]
    · intro n hnm
      have hnot : x ∉ B n := Set.disjoint_left.mp (hB_disj hnm.symm) hxm
      rw [Set.indicator_of_notMem hnot]
  have hg_off_B : ∀ {x : sierpinskiGasket}, x ∉ ⋃ n : ℕ, B n → g x = 0 := by
    intro x hx
    have hnone : ∀ n : ℕ, x ∉ B n := fun n hxn ↦ hx (Set.mem_iUnion.mpr ⟨n, hxn⟩)
    simp [g, hnone]
  refine ⟨g, hg_meas, ?_, ?_⟩
  · have hae0 : g =ᵐ[μ'] 0 := by
      have hnull_U : μ' (⋃ n : ℕ, B n) = 0 :=
        measure_mono_null (Set.iUnion_subset hBA) hA_p'
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {x : sierpinskiGasket | ¬ g x = 0} ⊆ ⋃ n : ℕ, B n := fun x hx ↦ by
        by_contra hmem
        exact hx (hg_off_B hmem)
      exact measure_mono_null hsub hnull_U
    exact (memLp_congr_ae hae0).mpr (MemLp.zero)
  · intro hg_mem
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
    have hlin_top : ∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂μ = ⊤ := by
      have hsum_eq :
          (∑' m : ℕ, ∫⁻ x in B m, ‖g x‖ₑ ^ q.toReal ∂μ) =
          ∫⁻ x in ⋃ m : ℕ, B m, ‖g x‖ₑ ^ q.toReal ∂μ :=
        (lintegral_iUnion hB_meas hB_disj _).symm
      have hterm_one : ∀ m : ℕ, ∫⁻ x in B m, ‖g x‖ₑ ^ q.toReal ∂μ = 1 := by
        intro m
        have hcongr : EqOn (fun x ↦ ‖g x‖ₑ ^ q.toReal) (fun _ ↦ (μ (B m))⁻¹) (B m) := by
          intro x hxm
          dsimp only
          rw [hg_on_B m hxm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hc_nonneg m),
            ENNReal.ofReal_rpow_of_nonneg (hc_nonneg m) hq_pos.le]
          have hpow : (c m) ^ q.toReal = (μ.real (B m))⁻¹ := by
            change (μ.real (B m) ^ (-(1 / q.toReal))) ^ q.toReal = (μ.real (B m))⁻¹
            rw [← Real.rpow_mul measureReal_nonneg,
              neg_mul, one_div_mul_cancel hq_pos.ne', Real.rpow_neg_one]
          rw [hpow, Measure.real,
            ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos (hB_pos m).ne' (measure_ne_top μ (B m))),
            ENNReal.ofReal_toReal (measure_ne_top μ (B m))]
        rw [setLIntegral_congr_fun (hB_meas m) hcongr,
          setLIntegral_const, mul_comm,
          ENNReal.mul_inv_cancel (hB_pos m).ne' (measure_ne_top μ (B m))]
      have hsum_top : (∑' m : ℕ, ∫⁻ x in B m, ‖g x‖ₑ ^ q.toReal ∂μ) = ⊤ := by
        simp_rw [hterm_one]
        exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
      exact top_unique (hsum_top ▸ hsum_eq.trans_le (setLIntegral_le_lintegral _ _))
    have hfin := (hg_mem.integrable_norm_rpow hq0 hq).hasFiniteIntegral
    have hfin' : ∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂μ < ⊤ := by
      have hcongr_norm : ∀ x : sierpinskiGasket, ‖‖g x‖ ^ q.toReal‖ₑ = ‖g x‖ₑ ^ q.toReal :=
        fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (g x)) hq_pos.le, ofReal_norm]
      simpa only [HasFiniteIntegral, hcongr_norm] using hfin
    exact hfin'.ne hlin_top

/-- For any two distinct probability weight vectors $p \ne p'$ and every $1 \le q < \infty$,
neither $\mathcal{L}_q(SG, \nu_p) \subseteq \mathcal{L}_q(SG, \nu_{p'})$ nor
$\mathcal{L}_q(SG, \nu_{p'}) \subseteq \mathcal{L}_q(SG, \nu_p)$ holds. -/
theorem exists_memLp_and_not_memLp_of_ne {p p' : SGProbVec} (hne : p ≠ p')
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤) :
    (∃ g : sierpinskiGasket → ℝ, Measurable g ∧
      MemLp g q (sgSelfSimilarMeasure p) ∧ ¬ MemLp g q (sgSelfSimilarMeasure p')) ∧
    (∃ g : sierpinskiGasket → ℝ, Measurable g ∧
      MemLp g q (sgSelfSimilarMeasure p') ∧ ¬ MemLp g q (sgSelfSimilarMeasure p)) :=
  ⟨exists_memLp_and_not_memLp_one_dir hne.symm q hq,
   exists_memLp_and_not_memLp_one_dir hne q hq⟩

end InfiniteDimensionalAndSingularity

end Papers.arxiv_2508_14436
