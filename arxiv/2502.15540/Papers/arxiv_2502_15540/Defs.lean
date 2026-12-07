module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Generalization Guarantees for Representation Learning via Data-Dependent
   Gaussian Mixture Priors", arXiv:2502.15540 (v2), https://arxiv.org/abs/2502.15540. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Representation Learning Setup, Symmetric Priors, and Binary Entropy Functions

This module formalizes the mathematical setup of multi-class representation learning under
stochastic encoder-decoder architectures, symmetric and strongly symmetric data-dependent latent
priors, minimum description length via Kullback-Leibler divergence, and the binary
Jensen-Shannon entropy functions used in generalization bounds under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_15540.sampleLaw`, `datasetFeatures`, `datasetLabels`, `empLabelDist`,
  `empLabelL1Dist`: i.i.d. sample distribution $\mu^{\otimes n}$, feature/label projections, and
  empirical label distribution with its $\ell_1$ discrepancy.
* `Papers.arxiv_2502_15540.concat2n`, `firstHalf2n`, `secondHalf2n`, `concat2nMeasurableEquiv`,
  `permVec`, `PreservesLabels`: $2n$-sample concatenation, projections, coordinate permutations,
  and label-preserving permutations on $\mathrm{Fin}(2n)$.
* `Papers.arxiv_2502_15540.predKernel`, `latentVecKernel`, `decVecKernel`, `predVecKernel`,
  `latent2nKernel`: stochastic encoder-decoder Markov kernels on single samples, $n$-samples, and
  paired $2n$-samples.
* `Papers.arxiv_2502_15540.sampleLoss`, `popRisk`, `empRisk`, `genError`, `empZeroOneLoss`:
  expected $0$-$1$ sample loss, population risk, empirical risk, generalization error, and
  prediction-level $0$-$1$ loss.
* `Papers.arxiv_2502_15540.IsSymmetricPrior`, `IsStronglySymmetricPrior`,
  `liftStronglySymmetricPrior`, `perLabelPriorKernel`, `baseSS'WLaw`, `postJoint2nKernel`,
  `priorJoint2nKernel`, `postPred2nKernel`, `priorPred2nKernel`, `fullLawP1`, `fullLawP2`,
  `predLawP1`, `predLawP2`, `mdlENNReal`, `mdl`: symmetric conditional latent priors, joint laws,
  and minimum description length $\mathrm{MDL}(\mathbf{Q})$.
* `Papers.arxiv_2502_15540.binEntropy2`, `hD`, `hC`, `hLabelShift`, `hDInv`: base-$2$ binary
  Shannon entropy $h_b$, binary Jensen-Shannon divergence $h_D$, label-shift envelope $h_C$,
  empirical label-shift penalty $h_{\mathbf{y}, \mathbf{y}', \hat{\mathbf{y}}, \hat{\mathbf{y}}'}$,
  and upper inverse $h_D^{-1}$.

## Source correspondence

* `arXiv:2502.15540v2`, Section 2: data distribution, encoder-decoder
  Markov kernels (`Eq. (1)`), risks (`Eqs. (2)--(5)`), and symmetric priors.
* `arXiv:2502.15540v2`, Section 3.1: functions $h_b$, $h_D$, $h_C$, $h_{\mathbf{y}, \mathbf{y}',
  \hat{\mathbf{y}},
  \hat{\mathbf{y}}'}$, and $\mathrm{MDL}(\mathbf{Q})$.
* `arXiv:2502.15540v2`, Appendix A: inverse function $h_D^{-1}$.
* `arXiv:2502.15540v2`, Appendix D and Appendix G.1: $2n$-concatenation permutations, strongly
  symmetric
  priors, per-label product priors, and joint distributions $P_1, P_2, P'_1, P'_2$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_15540

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-! ### 1. Datasets, Features, Labels, and Empirical Label Distributions -/

section Datasets

variable {X : Type*} [MeasurableSpace X] {C n : ℕ}

/-- The i.i.d. $n$-sample product law $\mu^{\otimes n}$ on `Fin n → X × Fin C`. -/
noncomputable def sampleLaw (μ : Measure (X × Fin C)) (n : ℕ) : Measure (Fin n → X × Fin C) :=
  Measure.pi fun _ ↦ μ

theorem sampleLaw_def (μ : Measure (X × Fin C)) (n : ℕ) :
    sampleLaw μ n = Measure.pi fun _ ↦ μ := by rfl

/-- When $\mu$ is a probability measure, `sampleLaw μ n` is a probability measure. -/
instance instIsProbabilityMeasureSampleLaw (μ : Measure (X × Fin C)) (n : ℕ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (sampleLaw μ n) := by
  rw [sampleLaw_def]; infer_instance

/-- Feature vector $\mathbf{x} \in \mathcal{X}^n$ extracted from a dataset $s$. -/
def datasetFeatures {X : Type*} {C n : ℕ} (s : Fin n → X × Fin C) : Fin n → X :=
  fun i ↦ (s i).1

theorem datasetFeatures_def {X : Type*} {C n : ℕ} :
    datasetFeatures (X := X) (C := C) (n := n) = fun s i ↦ (s i).1 := by rfl

@[simp, grind =]
theorem datasetFeatures_apply {X : Type*} {C n : ℕ} (s : Fin n → X × Fin C) (i : Fin n) :
    datasetFeatures s i = (s i).1 := by rfl

/-- Measurability of feature extraction `datasetFeatures`. -/
@[fun_prop]
theorem measurable_datasetFeatures :
    Measurable (datasetFeatures (X := X) (C := C) (n := n)) := by
  unfold datasetFeatures; fun_prop

/-- Label vector $\mathbf{y} \in [C]^n$ extracted from a dataset $s$. -/
def datasetLabels {X : Type*} {C n : ℕ} (s : Fin n → X × Fin C) : Fin n → Fin C :=
  fun i ↦ (s i).2

theorem datasetLabels_def {X : Type*} {C n : ℕ} :
    datasetLabels (X := X) (C := C) (n := n) = fun s i ↦ (s i).2 := by rfl

@[simp, grind =]
theorem datasetLabels_apply {X : Type*} {C n : ℕ} (s : Fin n → X × Fin C) (i : Fin n) :
    datasetLabels s i = (s i).2 := by rfl

/-- Measurability of label extraction `datasetLabels`. -/
@[fun_prop]
theorem measurable_datasetLabels :
    Measurable (datasetLabels (X := X) (C := C) (n := n)) := by
  unfold datasetLabels; fun_prop

/-- Empirical class frequency $\hat{p}_{\mathbf{y}}(c)$ of label $c \in \mathrm{Fin}\,C$. -/
noncomputable def empLabelDist {n C : ℕ} (y : Fin n → Fin C) (c : Fin C) : ℝ :=
  ((Finset.univ.filter fun i : Fin n ↦ y i = c).card : ℝ) / n

theorem empLabelDist_def {n C : ℕ} (y : Fin n → Fin C) (c : Fin C) :
    empLabelDist y c = ((Finset.univ.filter fun i : Fin n ↦ y i = c).card : ℝ) / n := by rfl

/-- Empirical class frequencies are nonnegative. -/
theorem empLabelDist_nonneg {n C : ℕ} (y : Fin n → Fin C) (c : Fin C) :
    0 ≤ empLabelDist y c := by
  rw [empLabelDist_def]; positivity

/-- Empirical class frequencies are bounded above by $1$. -/
theorem empLabelDist_le_one {n C : ℕ} (y : Fin n → Fin C) (c : Fin C) :
    empLabelDist y c ≤ 1 := by
  rw [empLabelDist_def]
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp
  · have hcard : (Finset.univ.filter fun i : Fin n ↦ y i = c).card ≤ n := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ y i = c)
    exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hcard)

/-- For $0 < n$, the empirical label frequencies sum to $1$ across all classes. -/
theorem sum_empLabelDist {n C : ℕ} (hn : 0 < n) (y : Fin n → Fin C) :
    ∑ c : Fin C, empLabelDist y c = 1 := by
  simp only [empLabelDist_def, ← Finset.sum_div]
  have hsum : (∑ c : Fin C, ((Finset.univ.filter fun i : Fin n ↦ y i = c).card : ℝ)) = n := by
    norm_cast
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := y) (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin C)))
      (fun i _ ↦ Finset.mem_univ (y i))
    simpa using hfib.symm
  rw [hsum, div_self (Nat.cast_ne_zero.mpr hn.ne')]

/-- Measurability of `empLabelDist` in the label vector. -/
@[fun_prop]
theorem measurable_empLabelDist {n C : ℕ} (c : Fin C) :
    Measurable (fun y : Fin n → Fin C ↦ empLabelDist y c) :=
  Measurable.of_discrete

/-- Empirical label $\ell_1$ discrepancy $\|\hat{p}_{\mathbf{y}} - \hat{p}_{\mathbf{y}'}\|_1 =
\sum_{c} |\hat{p}_{\mathbf{y}}(c) - \hat{p}_{\mathbf{y}'}(c)|$. -/
noncomputable def empLabelL1Dist {n C : ℕ} (y y' : Fin n → Fin C) : ℝ :=
  ∑ c : Fin C, |empLabelDist y c - empLabelDist y' c|

theorem empLabelL1Dist_def {n C : ℕ} (y y' : Fin n → Fin C) :
    empLabelL1Dist y y' = ∑ c : Fin C, |empLabelDist y c - empLabelDist y' c| := by rfl

/-- Nonnegativity of the empirical label $\ell_1$ distance. -/
theorem empLabelL1Dist_nonneg {n C : ℕ} (y y' : Fin n → Fin C) :
    0 ≤ empLabelL1Dist y y' :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =]
theorem empLabelL1Dist_self {n C : ℕ} (y : Fin n → Fin C) :
    empLabelL1Dist y y = 0 := by simp [empLabelL1Dist_def]

/-- Symmetry of the empirical label $\ell_1$ distance. -/
theorem empLabelL1Dist_comm {n C : ℕ} (y y' : Fin n → Fin C) :
    empLabelL1Dist y y' = empLabelL1Dist y' y := by
  simp only [empLabelL1Dist_def, abs_sub_comm]

/-- The $\ell_1$ distance between two empirical label distributions is at most $2$. -/
theorem empLabelL1Dist_le_two {n C : ℕ} (y y' : Fin n → Fin C) :
    empLabelL1Dist y y' ≤ 2 := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp [empLabelL1Dist_def, empLabelDist_def]
  · calc empLabelL1Dist y y'
        = ∑ c : Fin C, |empLabelDist y c - empLabelDist y' c| := by rfl
      _ ≤ ∑ c : Fin C, (empLabelDist y c + empLabelDist y' c) := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          have hy := empLabelDist_nonneg y c
          have hy' := empLabelDist_nonneg y' c
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg hy, abs_of_nonneg hy'])
      _ = (∑ c : Fin C, empLabelDist y c) + ∑ c : Fin C, empLabelDist y' c :=
          Finset.sum_add_distrib
      _ = 2 := by rw [sum_empLabelDist hn y, sum_empLabelDist hn y']; norm_num

/-- Joint measurability of `empLabelL1Dist`. -/
@[fun_prop]
theorem measurable_empLabelL1Dist {n C : ℕ} :
    Measurable (fun p : (Fin n → Fin C) × (Fin n → Fin C) ↦ empLabelL1Dist p.1 p.2) :=
  Measurable.of_discrete

end Datasets

/-! ### 2. $2n$-Concatenation and Coordinate Permutations -/

section ConcatAndPerm

/-- Concatenation $(u, u') \in \alpha^{2n}$ of two $n$-vectors $u, u' \in \alpha^n$. -/
def concat2n {n : ℕ} {α : Type*} (u u' : Fin n → α) : Fin (2 * n) → α :=
  fun j ↦ if h : j.1 < n then u ⟨j.1, h⟩ else u' ⟨j.1 - n, by omega⟩

theorem concat2n_def {n : ℕ} {α : Type*} (u u' : Fin n → α) :
    concat2n u u' = fun j ↦ if h : j.1 < n then u ⟨j.1, h⟩ else u' ⟨j.1 - n, by omega⟩ := by rfl

@[simp, grind =]
theorem concat2n_apply_lt {n : ℕ} {α : Type*} (u u' : Fin n → α) {j : Fin (2 * n)}
    (h : j.1 < n) : concat2n u u' j = u ⟨j.1, h⟩ := by
  simp [concat2n, h]

@[simp, grind =]
theorem concat2n_apply_ge {n : ℕ} {α : Type*} (u u' : Fin n → α) {j : Fin (2 * n)}
    (h : n ≤ j.1) : concat2n u u' j = u' ⟨j.1 - n, by omega⟩ := by
  have hlt : ¬ j.1 < n := by omega
  simp [concat2n, hlt]

/-- First-$n$-coordinate projection $v_{1:n}$ of $v \in \alpha^{2n}$. -/
def firstHalf2n {n : ℕ} {α : Type*} (v : Fin (2 * n) → α) : Fin n → α :=
  fun i ↦ v ⟨i.1, by omega⟩

theorem firstHalf2n_def {n : ℕ} {α : Type*} (v : Fin (2 * n) → α) :
    firstHalf2n v = fun i ↦ v ⟨i.1, by omega⟩ := by rfl

@[simp, grind =]
theorem firstHalf2n_apply {n : ℕ} {α : Type*} (v : Fin (2 * n) → α) (i : Fin n) :
    firstHalf2n v i = v ⟨i.1, by omega⟩ := by rfl

/-- Second-$n$-coordinate projection $v_{n+1:2n}$ of $v \in \alpha^{2n}$. -/
def secondHalf2n {n : ℕ} {α : Type*} (v : Fin (2 * n) → α) : Fin n → α :=
  fun i ↦ v ⟨n + i.1, by omega⟩

theorem secondHalf2n_def {n : ℕ} {α : Type*} (v : Fin (2 * n) → α) :
    secondHalf2n v = fun i ↦ v ⟨n + i.1, by omega⟩ := by rfl

@[simp, grind =]
theorem secondHalf2n_apply {n : ℕ} {α : Type*} (v : Fin (2 * n) → α) (i : Fin n) :
    secondHalf2n v i = v ⟨n + i.1, by omega⟩ := by rfl

@[simp, grind =]
theorem firstHalf2n_concat2n {n : ℕ} {α : Type*} (u u' : Fin n → α) :
    firstHalf2n (concat2n u u') = u := by
  ext i; simp [concat2n, firstHalf2n, i.2]

@[simp, grind =]
theorem secondHalf2n_concat2n {n : ℕ} {α : Type*} (u u' : Fin n → α) :
    secondHalf2n (concat2n u u') = u' := by
  ext i
  have hlt : ¬ n + i.1 < n := by omega
  simp [concat2n, secondHalf2n, hlt]

@[simp, grind =]
theorem concat2n_firstHalf2n_secondHalf2n {n : ℕ} {α : Type*} (v : Fin (2 * n) → α) :
    concat2n (firstHalf2n v) (secondHalf2n v) = v := by
  ext j
  by_cases hj : j.1 < n
  · simp [concat2n, firstHalf2n, hj]
  · simp only [concat2n, secondHalf2n, hj, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega

/-- Joint measurability of `concat2n`. -/
@[fun_prop]
theorem measurable_concat2n {n : ℕ} {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : (Fin n → α) × (Fin n → α) ↦ concat2n p.1 p.2) := by
  rw [measurable_pi_iff]
  intro j
  by_cases hj : j.1 < n
  · simp only [concat2n_apply_lt _ _ hj]
    exact (measurable_pi_apply (⟨j.1, hj⟩ : Fin n)).comp measurable_fst
  · have hge : n ≤ j.1 := Nat.le_of_not_lt hj
    simp only [concat2n_apply_ge _ _ hge]
    exact (measurable_pi_apply (⟨j.1 - n, by omega⟩ : Fin n)).comp measurable_snd

/-- Measurability of `firstHalf2n`. -/
@[fun_prop]
theorem measurable_firstHalf2n {n : ℕ} {α : Type*} [MeasurableSpace α] :
    Measurable (firstHalf2n (n := n) (α := α)) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply (⟨i.1, by omega⟩ : Fin (2 * n))

/-- Measurability of `secondHalf2n`. -/
@[fun_prop]
theorem measurable_secondHalf2n {n : ℕ} {α : Type*} [MeasurableSpace α] :
    Measurable (secondHalf2n (n := n) (α := α)) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply (⟨n + i.1, by omega⟩ : Fin (2 * n))

/-- Measurable equivalence between pairs `(Fin n → α) × (Fin n → α)` and `Fin (2 * n) → α`. -/
def concat2nMeasurableEquiv (n : ℕ) (α : Type*) [MeasurableSpace α] :
    ((Fin n → α) × (Fin n → α)) ≃ᵐ (Fin (2 * n) → α) where
  toFun p := concat2n p.1 p.2
  invFun v := (firstHalf2n v, secondHalf2n v)
  left_inv p := by simp
  right_inv v := by simp
  measurable_toFun := measurable_concat2n
  measurable_invFun := measurable_firstHalf2n.prodMk measurable_secondHalf2n

@[simp, grind =]
theorem concat2nMeasurableEquiv_apply {n : ℕ} {α : Type*} [MeasurableSpace α]
    (p : (Fin n → α) × (Fin n → α)) :
    concat2nMeasurableEquiv n α p = concat2n p.1 p.2 := by rfl

@[simp, grind =]
theorem concat2nMeasurableEquiv_symm_apply {n : ℕ} {α : Type*} [MeasurableSpace α]
    (v : Fin (2 * n) → α) :
    (concat2nMeasurableEquiv n α).symm v = (firstHalf2n v, secondHalf2n v) := by rfl

/-- Coordinate reindexing $v_{\pi}(j) = v(\pi(j))$ of $v \in \alpha^m$ by a permutation
$\pi \in \mathrm{Perm}(\mathrm{Fin}\,m)$. -/
def permVec {m : ℕ} {α : Type*} (π : Equiv.Perm (Fin m)) (v : Fin m → α) : Fin m → α :=
  fun j ↦ v (π j)

theorem permVec_def {m : ℕ} {α : Type*} (π : Equiv.Perm (Fin m)) (v : Fin m → α) :
    permVec π v = fun j ↦ v (π j) := by rfl

@[simp, grind =]
theorem permVec_apply {m : ℕ} {α : Type*} (π : Equiv.Perm (Fin m)) (v : Fin m → α) (j : Fin m) :
    permVec π v j = v (π j) := by rfl

@[simp, grind =]
theorem permVec_one {m : ℕ} {α : Type*} (v : Fin m → α) :
    permVec (1 : Equiv.Perm (Fin m)) v = v := by rfl

theorem permVec_mul {m : ℕ} {α : Type*} (π₁ π₂ : Equiv.Perm (Fin m)) (v : Fin m → α) :
    permVec (π₁ * π₂) v = permVec π₂ (permVec π₁ v) := by rfl

@[simp, grind =]
theorem permVec_symm_permVec {m : ℕ} {α : Type*} (π : Equiv.Perm (Fin m)) (v : Fin m → α) :
    permVec π.symm (permVec π v) = v := by ext j; simp

@[simp, grind =]
theorem permVec_permVec_symm {m : ℕ} {α : Type*} (π : Equiv.Perm (Fin m)) (v : Fin m → α) :
    permVec π (permVec π.symm v) = v := by ext j; simp

/-- Measurability of `permVec π`. -/
@[fun_prop]
theorem measurable_permVec {m : ℕ} {α : Type*} [MeasurableSpace α] (π : Equiv.Perm (Fin m)) :
    Measurable (permVec π : (Fin m → α) → (Fin m → α)) := by
  rw [measurable_pi_iff]; intro j; exact measurable_pi_apply (π j)

/-- Pushing forward `Measure.pi μ` along `permVec π` permutes the factors to `fun j ↦ μ (π j)`. -/
theorem map_permVec_pi {m : ℕ} {α : Type*} [MeasurableSpace α] (μ : Fin m → Measure α)
    [∀ j, SigmaFinite (μ j)] (π : Equiv.Perm (Fin m)) :
    (Measure.pi μ).map (permVec π) = Measure.pi (fun j ↦ μ (π j)) := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_permVec π) (MeasurableSet.univ_pi hs)]
  have hpre : permVec π ⁻¹' Set.univ.pi s = Set.univ.pi (fun k ↦ s (π.symm k)) := by
    ext v
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, permVec_apply]
    exact ⟨fun h k ↦ by simpa using h (π.symm k), fun h j ↦ by simpa using h (π j)⟩
  rw [hpre, Measure.pi_pi]
  exact (Equiv.prod_comp π (fun k ↦ μ k (s (π.symm k)))).symm.trans
    (Finset.prod_congr rfl fun j _ ↦ by simp)

/-- A permutation $\pi \in \mathrm{Perm}(\mathrm{Fin}(2n))$ preserves the concatenated labels
$(\mathbf{y}, \mathbf{y}')$ if $(y, y')_{\pi(j)} = (y, y')_j$ for all $j \in \mathrm{Fin}(2n)$. -/
def PreservesLabels {n C : ℕ} (y y' : Fin n → Fin C) (π : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∀ j : Fin (2 * n), concat2n y y' (π j) = concat2n y y' j

theorem preservesLabels_def {n C : ℕ} (y y' : Fin n → Fin C) (π : Equiv.Perm (Fin (2 * n))) :
    PreservesLabels y y' π = ∀ j : Fin (2 * n), concat2n y y' (π j) = concat2n y y' j := by rfl

@[simp, grind =]
theorem preservesLabels_iff {n C : ℕ} (y y' : Fin n → Fin C) (π : Equiv.Perm (Fin (2 * n))) :
    PreservesLabels y y' π ↔ ∀ j : Fin (2 * n), concat2n y y' (π j) = concat2n y y' j := by rfl

/-- Equivalence between `PreservesLabels y y' π` and invariance of both $n$-sample halves. -/
theorem preservesLabels_iff_halves {n C : ℕ} (y y' : Fin n → Fin C)
    (π : Equiv.Perm (Fin (2 * n))) :
    PreservesLabels y y' π ↔
      firstHalf2n (permVec π (concat2n y y')) = y ∧
      secondHalf2n (permVec π (concat2n y y')) = y' := by
  constructor
  · intro h
    have hvec : permVec π (concat2n y y') = concat2n y y' := funext h
    rw [hvec, firstHalf2n_concat2n, secondHalf2n_concat2n]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩ j
    have hvec := congr_fun (concat2n_firstHalf2n_secondHalf2n (permVec π (concat2n y y'))) j
    rw [h1, h2] at hvec
    exact hvec.symm

theorem preservesLabels_one {n C : ℕ} (y y' : Fin n → Fin C) : PreservesLabels y y' 1 :=
  fun _ ↦ rfl

theorem PreservesLabels.symm {n C : ℕ} {y y' : Fin n → Fin C} {π : Equiv.Perm (Fin (2 * n))}
    (hπ : PreservesLabels y y' π) : PreservesLabels y y' π.symm :=
  fun j ↦ by simpa using (hπ (π.symm j)).symm

theorem PreservesLabels.mul {n C : ℕ} {y y' : Fin n → Fin C} {π₁ π₂ : Equiv.Perm (Fin (2 * n))}
    (h₁ : PreservesLabels y y' π₁) (h₂ : PreservesLabels y y' π₂) :
    PreservesLabels y y' (π₁ * π₂) :=
  fun j ↦ (h₁ (π₂ j)).trans (h₂ j)

end ConcatAndPerm

/-! ### 3. Encoder-Decoder Kernels, Prediction Channels, and Risks -/

section KernelsAndRisks

private noncomputable def finPiKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    (m : ℕ) → (Fin m → Kernel α β) → Kernel α (Fin m → β)
  | 0, _ => Kernel.deterministic (fun _ ↦ Fin.elim0) (by fun_prop)
  | m + 1, κ =>
      ((κ 0) ×ₖ finPiKernel m (fun i ↦ κ i.succ)).map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0).symm

private theorem isSFiniteKernel_finPiKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ (m : ℕ) (κ : Fin m → Kernel α β) [∀ i, IsSFiniteKernel (κ i)],
      IsSFiniteKernel (finPiKernel m κ)
  | 0, _, _ => by unfold finPiKernel; infer_instance
  | m + 1, κ, _ => by
      have : IsSFiniteKernel (finPiKernel m (fun i ↦ κ i.succ)) :=
        isSFiniteKernel_finPiKernel m (fun i ↦ κ i.succ)
      unfold finPiKernel; infer_instance

private theorem finPiKernel_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ (m : ℕ) (κ : Fin m → Kernel α β) [∀ i, IsFiniteKernel (κ i)] (a : α),
      finPiKernel m κ a = Measure.pi (fun i ↦ κ i a)
  | 0, κ, _, a => by
      simp only [finPiKernel, Kernel.deterministic_apply]
      exact (Measure.pi_of_empty (fun i : Fin 0 ↦ κ i a) Fin.elim0).symm
  | m + 1, κ, _, a => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0
      have : IsSFiniteKernel (finPiKernel m (fun i ↦ κ i.succ)) :=
        isSFiniteKernel_finPiKernel m (fun i ↦ κ i.succ)
      simp only [finPiKernel]
      rw [Kernel.map_apply _ e.symm.measurable, Kernel.prod_apply,
        finPiKernel_apply m (fun i ↦ κ i.succ) a]
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun i : Fin (m + 1) ↦ κ i a) 0
      simp only [Fin.succAbove_zero] at hmp
      rw [← hmp.map_eq, Measure.map_map e.symm.measurable e.measurable]
      simp [e]

private theorem isMarkovKernel_finPiKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : ℕ) (κ : Fin m → Kernel α β) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (finPiKernel m κ) :=
  ⟨fun a ↦ by rw [finPiKernel_apply m κ a]; infer_instance⟩

private theorem lintegral_fin_prod_pi {β : Type*} [MeasurableSpace β] :
    ∀ (m : ℕ) (μ : Fin m → Measure β) [∀ i, SigmaFinite (μ i)]
      (f : Fin m → β → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ u, (∏ i : Fin m, f i (u i)) ∂(Measure.pi μ) = ∏ i : Fin m, ∫⁻ b, f i b ∂(μ i)
  | 0, _, _, _, _ => by simp
  | m + 1, μ, _, f, hf => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove μ 0
      simp only [Fin.succAbove_zero] at hmp
      have hmeas_tail : Measurable (fun w : Fin m → β ↦ ∏ i : Fin m, f i.succ (w i)) := by
        fun_prop
      have hmeas_pair : Measurable (fun p : β × (Fin m → β) ↦
          f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i)) :=
        ((hf 0).comp measurable_fst).mul (hmeas_tail.comp measurable_snd)
      have heq : ∫⁻ u, (∏ i : Fin (m + 1), f i (u i)) ∂(Measure.pi μ) =
          ∫⁻ u, (fun p : β × (Fin m → β) ↦ f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i)) (e u)
            ∂(Measure.pi μ) := by
        refine lintegral_congr fun u ↦ ?_
        simp [e, Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
      rw [heq, hmp.lintegral_comp hmeas_pair, lintegral_prod _ hmeas_pair.aemeasurable]
      simp_rw [lintegral_const_mul _ hmeas_tail]
      rw [lintegral_mul_const _ (hf 0),
        lintegral_fin_prod_pi m (fun i ↦ μ i.succ) (fun i ↦ f i.succ) (fun i ↦ hf i.succ),
        Fin.prod_univ_succ]

variable {X U We Wd : Type*} [MeasurableSpace X] [MeasurableSpace U]
  [MeasurableSpace We] [MeasurableSpace Wd] {C : ℕ}

/-- Single-input prediction channel $P_{\hat{Y} \mid X, W}$ composing `enc` and `dec`. -/
noncomputable def predKernel (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C)) :
    Kernel (X × (We × Wd)) (Fin C) :=
  dec ∘ₖ (enc.comap (fun p : X × (We × Wd) ↦ (p.1, p.2.1)) (by fun_prop) ×ₖ
    Kernel.deterministic (fun p : X × (We × Wd) ↦ p.2.2) (by fun_prop))

theorem predKernel_def (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C)) :
    predKernel enc dec =
      dec ∘ₖ (enc.comap (fun p : X × (We × Wd) ↦ (p.1, p.2.1)) (by fun_prop) ×ₖ
        Kernel.deterministic (fun p : X × (We × Wd) ↦ p.2.2) (by fun_prop)) := by rfl

instance instIsMarkovKernelPredKernel (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsMarkovKernel enc] [IsMarkovKernel dec] : IsMarkovKernel (predKernel enc dec) := by
  rw [predKernel_def]; infer_instance

/-- Pointwise bind formula $P_{\hat{Y} \mid x, w} = \mathbb{E}_{U \sim P_{U \mid x, w_e}}
[P_{\hat{Y} \mid U, w_d}]$. -/
@[simp, grind =]
theorem predKernel_apply (enc : Kernel (X × We) U) [IsSFiniteKernel enc]
    (dec : Kernel (U × Wd) (Fin C)) (x : X) (w : We × Wd) :
    predKernel enc dec (x, w) = (enc (x, w.1)).bind (fun u ↦ dec (u, w.2)) := by
  ext s hs
  have hm_dec : Measurable (fun u : U ↦ dec (u, w.2)) := by fun_prop
  rw [predKernel_def, Kernel.comp_apply' _ _ _ hs,
    Kernel.lintegral_prod_deterministic _ _ _ (Kernel.measurable_coe dec hs)]
  simp only [Kernel.comap_apply]
  rw [Measure.bind_apply hs hm_dec.aemeasurable]

/-- $n$-sample product encoder kernel $P_{\mathbf{U} \mid \mathbf{X}, W_e}$. -/
noncomputable def latentVecKernel (n : ℕ) (enc : Kernel (X × We) U) :
    Kernel ((Fin n → X) × We) (Fin n → U) :=
  finPiKernel n (fun i ↦ enc.comap (fun p : (Fin n → X) × We ↦ (p.1 i, p.2)) (by fun_prop))

instance instIsMarkovKernelLatentVecKernel (n : ℕ) (enc : Kernel (X × We) U)
    [IsMarkovKernel enc] : IsMarkovKernel (latentVecKernel n enc) :=
  isMarkovKernel_finPiKernel n _

@[simp, grind =]
theorem latentVecKernel_apply (n : ℕ) (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (x : Fin n → X) (we : We) :
    latentVecKernel n enc (x, we) = Measure.pi (fun i ↦ enc (x i, we)) := by
  simpa [latentVecKernel] using finPiKernel_apply n
    (fun i ↦ enc.comap (fun p : (Fin n → X) × We ↦ (p.1 i, p.2)) (by fun_prop)) (x, we)

/-- $n$-sample product decoder kernel $P_{\hat{\mathbf{Y}} \mid \mathbf{U}, W_d}$. -/
noncomputable def decVecKernel (n : ℕ) (dec : Kernel (U × Wd) (Fin C)) :
    Kernel ((Fin n → U) × Wd) (Fin n → Fin C) :=
  finPiKernel n (fun i ↦ dec.comap (fun p : (Fin n → U) × Wd ↦ (p.1 i, p.2)) (by fun_prop))

instance instIsMarkovKernelDecVecKernel (n : ℕ) (dec : Kernel (U × Wd) (Fin C))
    [IsMarkovKernel dec] : IsMarkovKernel (decVecKernel n dec) :=
  isMarkovKernel_finPiKernel n _

@[simp, grind =]
theorem decVecKernel_apply (n : ℕ) (dec : Kernel (U × Wd) (Fin C)) [IsMarkovKernel dec]
    (u : Fin n → U) (wd : Wd) :
    decVecKernel n dec (u, wd) = Measure.pi (fun i ↦ dec (u i, wd)) := by
  simpa [decVecKernel] using finPiKernel_apply n
    (fun i ↦ dec.comap (fun p : (Fin n → U) × Wd ↦ (p.1 i, p.2)) (by fun_prop)) (u, wd)

/-- $n$-sample product prediction kernel $P_{\hat{\mathbf{Y}} \mid \mathbf{X}, W}$. -/
noncomputable def predVecKernel (n : ℕ) (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C)) :
    Kernel ((Fin n → X) × (We × Wd)) (Fin n → Fin C) :=
  finPiKernel n (fun i ↦
    (predKernel enc dec).comap (fun p : (Fin n → X) × (We × Wd) ↦ (p.1 i, p.2)) (by fun_prop))

instance instIsMarkovKernelPredVecKernel (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) [IsMarkovKernel enc] [IsMarkovKernel dec] :
    IsMarkovKernel (predVecKernel n enc dec) :=
  isMarkovKernel_finPiKernel n _

@[simp, grind =]
theorem predVecKernel_apply (n : ℕ) (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsMarkovKernel enc] [IsMarkovKernel dec] (x : Fin n → X) (w : We × Wd) :
    predVecKernel n enc dec (x, w) = Measure.pi (fun i ↦ predKernel enc dec (x i, w)) := by
  simpa [predVecKernel] using finPiKernel_apply n
    (fun i ↦ (predKernel enc dec).comap
      (fun p : (Fin n → X) × (We × Wd) ↦ (p.1 i, p.2)) (by fun_prop)) (x, w)

/-- $2n$-sample product latent kernel $P_{\mathbf{U}, \mathbf{U}' \mid \mathbf{X}, \mathbf{X}',
W_e}$. -/
noncomputable def latent2nKernel (n : ℕ) (enc : Kernel (X × We) U) :
    Kernel ((Fin n → X) × (Fin n → X) × We) (Fin (2 * n) → U) :=
  finPiKernel (2 * n) (fun j ↦ enc.comap
    (fun p : (Fin n → X) × (Fin n → X) × We ↦ (concat2n p.1 p.2.1 j, p.2.2)) (by fun_prop))

instance instIsMarkovKernelLatent2nKernel (n : ℕ) (enc : Kernel (X × We) U)
    [IsMarkovKernel enc] : IsMarkovKernel (latent2nKernel n enc) :=
  isMarkovKernel_finPiKernel (2 * n) _

@[simp, grind =]
theorem latent2nKernel_apply (n : ℕ) (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (x x' : Fin n → X) (we : We) :
    latent2nKernel n enc (x, x', we) = Measure.pi (fun j ↦ enc (concat2n x x' j, we)) := by
  simpa [latent2nKernel] using finPiKernel_apply (2 * n)
    (fun j ↦ enc.comap
      (fun p : (Fin n → X) × (Fin n → X) × We ↦ (concat2n p.1 p.2.1 j, p.2.2)) (by fun_prop))
    (x, x', we)

/-- Expected $0$-$1$ sample loss $\ell(z, w) = \mathbb{E}_{\hat{Y} \sim P_{\hat{Y} \mid x, w}}
[\mathbf{1}_{y \neq \hat{Y}}]$. -/
noncomputable def sampleLoss (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (z : X × Fin C) (w : We × Wd) : ℝ :=
  ∫ yHat, (if z.2 ≠ yHat then (1 : ℝ) else 0) ∂(predKernel enc dec (z.1, w))

theorem sampleLoss_def (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (z : X × Fin C) (w : We × Wd) :
    sampleLoss enc dec z w =
      ∫ yHat, (if z.2 ≠ yHat then (1 : ℝ) else 0) ∂(predKernel enc dec (z.1, w)) := by rfl

/-- Probability-of-misclassification representation of `sampleLoss`. -/
theorem sampleLoss_eq_measureReal (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (z : X × Fin C) (w : We × Wd) :
    sampleLoss enc dec z w = (predKernel enc dec (z.1, w)).real {yHat : Fin C | z.2 ≠ yHat} := by
  rw [sampleLoss_def]
  have hind : (fun yHat : Fin C ↦ if z.2 ≠ yHat then (1 : ℝ) else 0) =
      {yHat : Fin C | z.2 ≠ yHat}.indicator 1 := by
    ext yHat; by_cases h : z.2 ≠ yHat <;> simp [h]
  rw [hind, integral_indicator_one MeasurableSet.of_discrete]

/-- Iterated expectation formula $\ell(z, w) = \mathbb{E}_{U \sim P_{U \mid x, w_e}}
\mathbb{E}_{\hat{Y} \sim P_{\hat{Y} \mid U, w_d}}[\mathbf{1}_{y \neq \hat{Y}}]$. -/
theorem sampleLoss_eq_iterated_integral (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsMarkovKernel enc] [IsMarkovKernel dec] (z : X × Fin C) (w : We × Wd) :
    sampleLoss enc dec z w =
      ∫ u, (∫ yHat, (if z.2 ≠ yHat then (1 : ℝ) else 0) ∂(dec (u, w.2))) ∂(enc (z.1, w.1)) := by
  rw [sampleLoss_def, integral_fintype Integrable.of_finite]
  have hterm : ∀ yHat : Fin C,
      (predKernel enc dec (z.1, w)).real {yHat} • (if z.2 ≠ yHat then (1 : ℝ) else 0) =
        ∫ u, (dec (u, w.2)).real {yHat} • (if z.2 ≠ yHat then (1 : ℝ) else 0)
          ∂(enc (z.1, w.1)) := by
    intro yHat
    simp only [smul_eq_mul, integral_mul_const]
    congr 1
    have hm_dec : Measurable (fun u : U ↦ dec (u, w.2)) := by fun_prop
    have hm_eval : Measurable (fun u : U ↦ dec (u, w.2) {yHat}) :=
      (Kernel.measurable_coe dec (MeasurableSet.singleton yHat)).comp
        (measurable_id.prodMk measurable_const)
    rw [Measure.real, predKernel_apply,
      Measure.bind_apply (MeasurableSet.singleton yHat) hm_dec.aemeasurable,
      ← integral_toReal hm_eval.aemeasurable
        (Filter.Eventually.of_forall fun u ↦ prob_le_one.trans_lt ENNReal.one_lt_top)]; rfl
  simp_rw [hterm]
  have hint : ∀ yHat ∈ (Finset.univ : Finset (Fin C)),
      Integrable (fun u : U ↦ (dec (u, w.2)).real {yHat} • (if z.2 ≠ yHat then (1 : ℝ) else 0))
        (enc (z.1, w.1)) := by
    intro yHat _
    have hm : Measurable (fun u : U ↦
        (dec (u, w.2)).real {yHat} • (if z.2 ≠ yHat then (1 : ℝ) else 0)) := by
      simp only [smul_eq_mul]
      exact (((Kernel.measurable_coe dec (MeasurableSet.singleton yHat)).comp
        (measurable_id.prodMk measurable_const)).ennreal_toReal).mul measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u ↦ ?_)
    have hle : (dec (u, w.2)).real {yHat} ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hnn : 0 ≤ (dec (u, w.2)).real {yHat} := ENNReal.toReal_nonneg
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg hnn, hle]
  rw [← integral_finsetSum Finset.univ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [integral_fintype Integrable.of_finite]

/-- Nonnegativity of `sampleLoss`. -/
theorem sampleLoss_nonneg (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (z : X × Fin C) (w : We × Wd) : 0 ≤ sampleLoss enc dec z w := by
  rw [sampleLoss_eq_measureReal]; exact measureReal_nonneg

/-- Upper bound `sampleLoss ≤ 1` for Markov encoder-decoder kernels. -/
theorem sampleLoss_le_one (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsMarkovKernel enc] [IsMarkovKernel dec] (z : X × Fin C) (w : We × Wd) :
    sampleLoss enc dec z w ≤ 1 := by
  rw [sampleLoss_eq_measureReal, Measure.real]
  have hle : predKernel enc dec (z.1, w) {yHat : Fin C | z.2 ≠ yHat} ≤ 1 := prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (hle.trans_eq ENNReal.ofReal_one.symm)

private theorem measurable_sampleLoss_comp {α : Type*} [MeasurableSpace α]
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    {fx : α → X} {fy : α → Fin C} {fw : α → We × Wd}
    (hfx : Measurable fx) (hfy : Measurable fy) (hfw : Measurable fw) :
    Measurable (fun a : α ↦ sampleLoss enc dec (fx a, fy a) (fw a)) := by
  have heq : (fun a : α ↦ sampleLoss enc dec (fx a, fy a) (fw a)) =
      fun a ↦ ∑ c : Fin C,
        if fy a = c then (predKernel enc dec (fx a, fw a) ({c}ᶜ : Set (Fin C))).toReal else 0 := by
    ext a
    rw [sampleLoss_eq_measureReal, Measure.real, Finset.sum_ite_eq Finset.univ (fy a)]
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 2; ext yHat; simp [ne_comm]
  rw [heq]
  refine Finset.measurable_fun_sum Finset.univ fun c _ ↦ ?_
  have hm_set : MeasurableSet {a : α | fy a = c} := hfy (MeasurableSet.singleton c)
  have hm_val : Measurable (fun a : α ↦
      (predKernel enc dec (fx a, fw a) ({c}ᶜ : Set (Fin C))).toReal) :=
    ((Kernel.measurable_coe (predKernel enc dec) (MeasurableSet.singleton c).compl).comp
      (hfx.prodMk hfw)).ennreal_toReal
  exact Measurable.ite hm_set hm_val measurable_const

/-- Joint measurability of `sampleLoss` on `(X × Fin C) × (We × Wd)`. -/
@[fun_prop]
theorem measurable_sampleLoss (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C)) :
    Measurable (fun p : (X × Fin C) × (We × Wd) ↦ sampleLoss enc dec p.1 p.2) :=
  measurable_sampleLoss_comp enc dec
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd

/-- Population risk $\mathcal{L}(w) = \mathbb{E}_{Z \sim \mu}[\ell(Z, w)]$. -/
noncomputable def popRisk (μ : Measure (X × Fin C)) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) (w : We × Wd) : ℝ :=
  ∫ z, sampleLoss enc dec z w ∂μ

theorem popRisk_def (μ : Measure (X × Fin C)) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) (w : We × Wd) :
    popRisk μ enc dec w = ∫ z, sampleLoss enc dec z w ∂μ := by rfl

theorem popRisk_nonneg (μ : Measure (X × Fin C)) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) (w : We × Wd) : 0 ≤ popRisk μ enc dec w :=
  integral_nonneg fun z ↦ sampleLoss_nonneg enc dec z w

theorem popRisk_le_one (μ : Measure (X × Fin C)) [IsProbabilityMeasure μ]
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsMarkovKernel enc] [IsMarkovKernel dec] (w : We × Wd) :
    popRisk μ enc dec w ≤ 1 := by
  rw [popRisk_def]
  have hm : Measurable (fun z : X × Fin C ↦ sampleLoss enc dec z w) :=
    measurable_sampleLoss_comp enc dec measurable_fst measurable_snd measurable_const
  have hint : Integrable (fun z ↦ sampleLoss enc dec z w) μ :=
    Integrable.of_mem_Icc 0 1 hm.aemeasurable
      (Filter.Eventually.of_forall fun z ↦
        ⟨sampleLoss_nonneg enc dec z w, sampleLoss_le_one enc dec z w⟩)
  calc ∫ z, sampleLoss enc dec z w ∂μ
      ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono hint (integrable_const 1)
          (fun z ↦ sampleLoss_le_one enc dec z w)
    _ = 1 := by simp

/-- Measurability of `popRisk` in the hypothesis $w$ for S-finite data distributions $\mu$. -/
@[fun_prop]
theorem measurable_popRisk (μ : Measure (X × Fin C)) [SFinite μ]
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C)) :
    Measurable (popRisk μ enc dec) := by
  unfold popRisk
  exact (StronglyMeasurable.integral_prod_left'
    (measurable_sampleLoss enc dec).stronglyMeasurable).measurable

/-- Empirical risk $\hat{\mathcal{L}}(s, w) = \frac{1}{n}\sum_{i=1}^n \ell(z_i, w)$. -/
noncomputable def empRisk {n : ℕ} (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (s : Fin n → X × Fin C) (w : We × Wd) : ℝ :=
  (∑ i : Fin n, sampleLoss enc dec (s i) w) / n

theorem empRisk_def {n : ℕ} (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (s : Fin n → X × Fin C) (w : We × Wd) :
    empRisk enc dec s w = (∑ i : Fin n, sampleLoss enc dec (s i) w) / n := by rfl

theorem empRisk_nonneg {n : ℕ} (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (s : Fin n → X × Fin C) (w : We × Wd) : 0 ≤ empRisk enc dec s w := by
  rw [empRisk_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ sampleLoss_nonneg enc dec (s i) w)
    (Nat.cast_nonneg n)

theorem empRisk_le_one {n : ℕ} (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsMarkovKernel enc] [IsMarkovKernel dec] (s : Fin n → X × Fin C) (w : We × Wd) :
    empRisk enc dec s w ≤ 1 := by
  rw [empRisk_def]
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp
  · refine (div_le_one (Nat.cast_pos.mpr hn)).mpr ?_
    calc ∑ i : Fin n, sampleLoss enc dec (s i) w
        ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ sampleLoss_le_one enc dec (s i) w
      _ = n := by simp

/-- Joint measurability of `empRisk` in $(s, w)$. -/
@[fun_prop]
theorem measurable_empRisk {n : ℕ} (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C)) :
    Measurable (fun p : (Fin n → X × Fin C) × (We × Wd) ↦ empRisk enc dec p.1 p.2) := by
  unfold empRisk
  refine (Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_).div_const _
  exact measurable_sampleLoss_comp enc dec
    (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
    (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))
    measurable_snd

/-- Generalization error $\mathrm{gen}(s, w) = \mathcal{L}(w) - \hat{\mathcal{L}}(s, w)$. -/
noncomputable def genError {n : ℕ} (μ : Measure (X × Fin C)) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) (s : Fin n → X × Fin C) (w : We × Wd) : ℝ :=
  popRisk μ enc dec w - empRisk enc dec s w

theorem genError_def {n : ℕ} (μ : Measure (X × Fin C)) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) (s : Fin n → X × Fin C) (w : We × Wd) :
    genError μ enc dec s w = popRisk μ enc dec w - empRisk enc dec s w := by rfl

/-- Joint measurability of `genError` in $(s, w)$ for S-finite $\mu$. -/
@[fun_prop]
theorem measurable_genError {n : ℕ} (μ : Measure (X × Fin C)) [SFinite μ]
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C)) :
    Measurable (fun p : (Fin n → X × Fin C) × (We × Wd) ↦ genError μ enc dec p.1 p.2) :=
  ((measurable_popRisk μ enc dec).comp measurable_snd).sub (measurable_empRisk enc dec)

/-- Empirical prediction-level $0$-$1$ loss $\hat{\mathcal{L}}(\mathbf{y}, \hat{\mathbf{y}})$. -/
noncomputable def empZeroOneLoss {n C : ℕ} (y yHat : Fin n → Fin C) : ℝ :=
  (∑ i : Fin n, if yHat i ≠ y i then (1 : ℝ) else 0) / n

theorem empZeroOneLoss_def {n C : ℕ} (y yHat : Fin n → Fin C) :
    empZeroOneLoss y yHat = (∑ i : Fin n, if yHat i ≠ y i then (1 : ℝ) else 0) / n := by rfl

theorem empZeroOneLoss_nonneg {n C : ℕ} (y yHat : Fin n → Fin C) :
    0 ≤ empZeroOneLoss y yHat := by
  rw [empZeroOneLoss_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg n)

theorem empZeroOneLoss_le_one {n C : ℕ} (y yHat : Fin n → Fin C) :
    empZeroOneLoss y yHat ≤ 1 := by
  rw [empZeroOneLoss_def]
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp
  · refine (div_le_one (Nat.cast_pos.mpr hn)).mpr ?_
    calc ∑ i : Fin n, (if yHat i ≠ y i then (1 : ℝ) else 0)
        ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = n := by simp

theorem empZeroOneLoss_mem_Icc {n C : ℕ} (y yHat : Fin n → Fin C) :
    empZeroOneLoss y yHat ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨empZeroOneLoss_nonneg y yHat, empZeroOneLoss_le_one y yHat⟩

/-- Permutation invariance of `empZeroOneLoss` under simultaneous reindexing. -/
@[simp, grind =]
theorem empZeroOneLoss_comp_perm {n C : ℕ} (y yHat : Fin n → Fin C) (σ : Equiv.Perm (Fin n)) :
    empZeroOneLoss (y ∘ σ) (yHat ∘ σ) = empZeroOneLoss y yHat := by
  simp only [empZeroOneLoss_def, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i ↦ if yHat i ≠ y i then (1 : ℝ) else 0)]

/-- Joint measurability of `empZeroOneLoss`. -/
@[fun_prop]
theorem measurable_empZeroOneLoss {n C : ℕ} :
    Measurable (fun p : (Fin n → Fin C) × (Fin n → Fin C) ↦ empZeroOneLoss p.1 p.2) :=
  Measurable.of_discrete

/-- Expectation identity $\hat{\mathcal{L}}(s, w) = \mathbb{E}_{\hat{\mathbf{Y}} \sim
P_{\hat{\mathbf{Y}} \mid \mathbf{x}, w}}[\hat{\mathcal{L}}(\mathbf{y}, \hat{\mathbf{Y}})]$. -/
theorem empRisk_eq_integral_empZeroOneLoss {n : ℕ} (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) [IsMarkovKernel enc] [IsMarkovKernel dec]
    (s : Fin n → X × Fin C) (w : We × Wd) :
    empRisk enc dec s w =
      ∫ yHat, empZeroOneLoss (datasetLabels s) yHat ∂(predVecKernel n enc dec
        (datasetFeatures s, w)) := by
  simp only [empRisk_def, empZeroOneLoss_def, integral_div]
  rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [predVecKernel_apply]
  have hmp := MeasureTheory.measurePreserving_eval
    (fun j : Fin n ↦ predKernel enc dec ((s j).1, w)) i
  have hf : Measurable (fun c : Fin C ↦ if c ≠ (s i).2 then (1 : ℝ) else 0) :=
    Measurable.of_discrete
  have hmap := integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable
    (μ := Measure.pi (fun j : Fin n ↦ predKernel enc dec ((s j).1, w)))
  rw [hmp.map_eq] at hmap
  simp only [datasetFeatures_apply, datasetLabels_apply]
  rw [← hmap, sampleLoss_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun yHat ↦ ?_)
  simp [ne_comm]

/-- Ghost-sample unbiasedness: for $0 < n$ and probability distribution $\mu$,
$\mathbb{E}_{S' \sim \mu^{\otimes n}}[\hat{\mathcal{L}}(S', w)] = \mathcal{L}(w)$. -/
theorem integral_sampleLaw_empRisk {n : ℕ} (hn : 0 < n) (μ : Measure (X × Fin C))
    [IsProbabilityMeasure μ] (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsMarkovKernel enc] [IsMarkovKernel dec] (w : We × Wd) :
    ∫ s', empRisk enc dec s' w ∂(sampleLaw μ n) = popRisk μ enc dec w := by
  simp only [empRisk_def, sampleLaw_def, integral_div]
  have hint_coord : ∀ i : Fin n,
      Integrable (fun s' : Fin n → X × Fin C ↦ sampleLoss enc dec (s' i) w)
        (Measure.pi fun _ : Fin n ↦ μ) := fun i ↦
    Integrable.of_mem_Icc 0 1
      ((measurable_sampleLoss_comp enc dec
        (measurable_fst.comp (measurable_pi_apply i))
        (measurable_snd.comp (measurable_pi_apply i))
        measurable_const).aemeasurable)
      (Filter.Eventually.of_forall fun s' ↦
        ⟨sampleLoss_nonneg enc dec (s' i) w, sampleLoss_le_one enc dec (s' i) w⟩)
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hint_coord i)]
  have hterm : ∀ i : Fin n,
      ∫ s' : Fin n → X × Fin C, sampleLoss enc dec (s' i) w ∂(Measure.pi fun _ ↦ μ) =
        popRisk μ enc dec w := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i
    have hm : Measurable (fun z : X × Fin C ↦ sampleLoss enc dec z w) :=
      measurable_sampleLoss_comp enc dec measurable_fst measurable_snd measurable_const
    have hmap := integral_map (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable
      (μ := Measure.pi (fun _ : Fin n ↦ μ))
    rw [hmp.map_eq] at hmap
    simpa [popRisk_def] using hmap.symm
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')

end KernelsAndRisks

/-! ### 4. Symmetric Priors, Joint Laws $P_1, P_2$, and $\mathrm{MDL}(\mathbf{Q})$ -/

section SymmetricPriorsAndMDL

variable {X U We Wd : Type*} [MeasurableSpace X] [MeasurableSpace U]
  [MeasurableSpace We] [MeasurableSpace Wd] {C n : ℕ}

/-- A conditional latent prior $\mathbf{Q}(U^{2n} \mid S, S', W_e)$ is symmetric if its pushforward
under `permVec π` is invariant for all label-preserving permutations $\pi$ of $(S, S')$. -/
def IsSymmetricPrior
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) : Prop :=
  ∀ s s' we (π : Equiv.Perm (Fin (2 * n))),
    PreservesLabels (datasetLabels s) (datasetLabels s') π →
      (Q (s, s', we)).map (permVec π) = Q (s, s', we)

theorem isSymmetricPrior_def
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) :
    IsSymmetricPrior Q = ∀ s s' we (π : Equiv.Perm (Fin (2 * n))),
      PreservesLabels (datasetLabels s) (datasetLabels s') π →
        (Q (s, s', we)).map (permVec π) = Q (s, s', we) := by rfl

@[simp, grind =]
theorem isSymmetricPrior_iff
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) :
    IsSymmetricPrior Q ↔ ∀ s s' we (π : Equiv.Perm (Fin (2 * n))),
      PreservesLabels (datasetLabels s) (datasetLabels s') π →
        (Q (s, s', we)).map (permVec π) = Q (s, s', we) := by rfl

/-- A label-only conditional prior $\mathbf{Q}_0(U^{2n} \mid \mathbf{Y}, \mathbf{Y}')$ is strongly
symmetric if it is invariant under all label-preserving permutations $\pi \in \mathrm{Perm}(2n)$. -/
def IsStronglySymmetricPrior
    (Q₀ : Kernel ((Fin n → Fin C) × (Fin n → Fin C)) (Fin (2 * n) → U)) : Prop :=
  ∀ y y' (π : Equiv.Perm (Fin (2 * n))),
    PreservesLabels y y' π → (Q₀ (y, y')).map (permVec π) = Q₀ (y, y')

theorem isStronglySymmetricPrior_def
    (Q₀ : Kernel ((Fin n → Fin C) × (Fin n → Fin C)) (Fin (2 * n) → U)) :
    IsStronglySymmetricPrior Q₀ = ∀ y y' (π : Equiv.Perm (Fin (2 * n))),
      PreservesLabels y y' π → (Q₀ (y, y')).map (permVec π) = Q₀ (y, y') := by rfl

@[simp, grind =]
theorem isStronglySymmetricPrior_iff
    (Q₀ : Kernel ((Fin n → Fin C) × (Fin n → Fin C)) (Fin (2 * n) → U)) :
    IsStronglySymmetricPrior Q₀ ↔ ∀ y y' (π : Equiv.Perm (Fin (2 * n))),
      PreservesLabels y y' π → (Q₀ (y, y')).map (permVec π) = Q₀ (y, y') := by rfl

/-- Pullback of a label-conditioned prior $Q_0(\cdot \mid \mathbf{Y}, \mathbf{Y}')$ to $(S, S',
W_e)$. -/
noncomputable def liftStronglySymmetricPrior
    (Q₀ : Kernel ((Fin n → Fin C) × (Fin n → Fin C)) (Fin (2 * n) → U)) :
    Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U) :=
  Q₀.comap (fun p ↦ (datasetLabels p.1, datasetLabels p.2.1)) (by fun_prop)

instance instIsMarkovKernelLiftStronglySymmetricPrior
    (Q₀ : Kernel ((Fin n → Fin C) × (Fin n → Fin C)) (Fin (2 * n) → U)) [IsMarkovKernel Q₀] :
    IsMarkovKernel (liftStronglySymmetricPrior (X := X) (We := We) Q₀) := by
  unfold liftStronglySymmetricPrior; infer_instance

@[simp, grind =]
theorem liftStronglySymmetricPrior_apply
    (Q₀ : Kernel ((Fin n → Fin C) × (Fin n → Fin C)) (Fin (2 * n) → U))
    (s s' : Fin n → X × Fin C) (we : We) :
    liftStronglySymmetricPrior Q₀ (s, s', we) = Q₀ (datasetLabels s, datasetLabels s') := by rfl

/-- Every strongly symmetric prior induces a symmetric prior upon pullback along dataset labels. -/
theorem IsStronglySymmetricPrior.isSymmetricPrior_lift
    {Q₀ : Kernel ((Fin n → Fin C) × (Fin n → Fin C)) (Fin (2 * n) → U)}
    (hQ₀ : IsStronglySymmetricPrior Q₀) :
    IsSymmetricPrior (liftStronglySymmetricPrior (X := X) (We := We) Q₀) :=
  fun s s' _ π hπ ↦ hQ₀ (datasetLabels s) (datasetLabels s') π hπ

/-- Per-label product prior $\bigotimes_{j=1}^{2n} Q_{(\mathbf{Y}, \mathbf{Y}')_j}$. -/
noncomputable def perLabelPriorKernel (n : ℕ) (Qc : Fin C → Measure U) :
    Kernel ((Fin n → Fin C) × (Fin n → Fin C)) (Fin (2 * n) → U) where
  toFun p := Measure.pi (fun j ↦ Qc (concat2n p.1 p.2 j))
  measurable' := Measurable.of_discrete

@[simp, grind =]
theorem perLabelPriorKernel_apply (n : ℕ) (Qc : Fin C → Measure U) (y y' : Fin n → Fin C) :
    perLabelPriorKernel n Qc (y, y') = Measure.pi (fun j ↦ Qc (concat2n y y' j)) := by rfl

instance instIsMarkovKernelPerLabelPriorKernel (n : ℕ) (Qc : Fin C → Measure U)
    [∀ c, IsProbabilityMeasure (Qc c)] : IsMarkovKernel (perLabelPriorKernel n Qc) :=
  ⟨fun _ ↦ by change IsProbabilityMeasure (Measure.pi _); infer_instance⟩

/-- Any per-label product prior $\bigotimes_{j=1}^{2n} Q_{(\mathbf{Y}, \mathbf{Y}')_j}$ is
strongly symmetric. -/
theorem isStronglySymmetricPrior_perLabelPriorKernel (n : ℕ) (Qc : Fin C → Measure U)
    [∀ c, IsProbabilityMeasure (Qc c)] :
    IsStronglySymmetricPrior (perLabelPriorKernel n Qc) := by
  intro y y' π hπ
  rw [perLabelPriorKernel_apply, map_permVec_pi]
  congr 1; ext j; rw [hπ j]

/-- Joint law $P_{S, S', W} = P_{S, W} \otimes P_{S'}$. -/
noncomputable def baseSS'WLaw (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) :
    Measure ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) :=
  sampleLaw μ n ⊗ₘ (Kernel.const (Fin n → X × Fin C) (sampleLaw μ n) ×ₖ alg)

theorem baseSS'WLaw_def (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) :
    baseSS'WLaw μ n alg =
      sampleLaw μ n ⊗ₘ (Kernel.const (Fin n → X × Fin C) (sampleLaw μ n) ×ₖ alg) := by rfl

instance instIsProbabilityMeasureBaseSS'WLaw (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) [IsProbabilityMeasure μ] [IsMarkovKernel alg] :
    IsProbabilityMeasure (baseSS'WLaw μ n alg) := by
  rw [baseSS'WLaw_def]; infer_instance

/-- Conditional joint posterior kernel $P'_1(\mathbf{U}, \mathbf{U}', \hat{\mathbf{Y}},
\hat{\mathbf{Y}}' \mid S, S', W)$. -/
noncomputable def postJoint2nKernel (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) :
    Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd))
      ((Fin (2 * n) → U) × (Fin (2 * n) → Fin C)) :=
  (latent2nKernel n enc).comap
      (fun p ↦ (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1)) (by fun_prop) ⊗ₖ
    (decVecKernel (2 * n) dec).comap (fun q ↦ (q.2, q.1.2.2.2)) (by fun_prop)

instance instIsMarkovKernelPostJoint2nKernel (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) [IsMarkovKernel enc] [IsMarkovKernel dec] :
    IsMarkovKernel (postJoint2nKernel n enc dec) := by
  unfold postJoint2nKernel; infer_instance

@[simp, grind =]
theorem postJoint2nKernel_apply (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) [IsMarkovKernel enc] [IsMarkovKernel dec]
    (s s' : Fin n → X × Fin C) (w : We × Wd) :
    postJoint2nKernel n enc dec (s, s', w) =
      latent2nKernel n enc (datasetFeatures s, datasetFeatures s', w.1) ⊗ₘ
        (decVecKernel (2 * n) dec).comap (fun u2n ↦ (u2n, w.2)) (by fun_prop) := by
  unfold postJoint2nKernel; rw [Kernel.compProd_apply_eq_compProd_sectR]; rfl

/-- Conditional joint prior-induced kernel $P'_2(\mathbf{U}, \mathbf{U}', \hat{\mathbf{Y}},
\hat{\mathbf{Y}}' \mid S, S', W)$. -/
noncomputable def priorJoint2nKernel (n : ℕ) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) :
    Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd))
      ((Fin (2 * n) → U) × (Fin (2 * n) → Fin C)) :=
  Q.comap (fun p ↦ (p.1, p.2.1, p.2.2.1)) (by fun_prop) ⊗ₖ
    (decVecKernel (2 * n) dec).comap (fun q ↦ (q.2, q.1.2.2.2)) (by fun_prop)

instance instIsMarkovKernelPriorJoint2nKernel (n : ℕ) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsMarkovKernel dec] [IsMarkovKernel Q] :
    IsMarkovKernel (priorJoint2nKernel n dec Q) := by
  unfold priorJoint2nKernel; infer_instance

@[simp, grind =]
theorem priorJoint2nKernel_apply (n : ℕ) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsMarkovKernel dec] [IsMarkovKernel Q] (s s' : Fin n → X × Fin C) (w : We × Wd) :
    priorJoint2nKernel n dec Q (s, s', w) =
      Q (s, s', w.1) ⊗ₘ
        (decVecKernel (2 * n) dec).comap (fun u2n ↦ (u2n, w.2)) (by fun_prop) := by
  unfold priorJoint2nKernel; rw [Kernel.compProd_apply_eq_compProd_sectR]; rfl

/-- Exact KL identity $D_{\mathrm{KL}}(P'_1 \| P'_2) =
D_{\mathrm{KL}}(P_{\mathbf{U}, \mathbf{U}' \mid \mathbf{X}, \mathbf{X}', W_e} \| \mathbf{Q})$. -/
theorem klDiv_postJoint2nKernel_priorJoint2nKernel (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsMarkovKernel enc] [IsMarkovKernel dec] [IsMarkovKernel Q]
    (s s' : Fin n → X × Fin C) (w : We × Wd) :
    klDiv (postJoint2nKernel n enc dec (s, s', w)) (priorJoint2nKernel n dec Q (s, s', w)) =
      klDiv (latent2nKernel n enc (datasetFeatures s, datasetFeatures s', w.1))
        (Q (s, s', w.1)) := by
  rw [postJoint2nKernel_apply, priorJoint2nKernel_apply, InformationTheory.klDiv_compProd_left]

/-- Conditional $2n$-prediction kernel under the posterior encoder-decoder model. -/
noncomputable def postPred2nKernel (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) :
    Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) (Fin (2 * n) → Fin C) :=
  Kernel.snd (postJoint2nKernel n enc dec)

instance instIsMarkovKernelPostPred2nKernel (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) [IsMarkovKernel enc] [IsMarkovKernel dec] :
    IsMarkovKernel (postPred2nKernel n enc dec) := by
  unfold postPred2nKernel; infer_instance

/-- Bind representation of `postPred2nKernel`. -/
theorem postPred2nKernel_eq_bind (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) [IsMarkovKernel enc] [IsMarkovKernel dec]
    (s s' : Fin n → X × Fin C) (w : We × Wd) :
    postPred2nKernel n enc dec (s, s', w) =
      (latent2nKernel n enc (datasetFeatures s, datasetFeatures s', w.1)).bind
        (fun u2n ↦ decVecKernel (2 * n) dec (u2n, w.2)) := by
  unfold postPred2nKernel
  rw [Kernel.snd_apply, postJoint2nKernel_apply, ← Measure.snd, Measure.snd_compProd]; rfl

/-- Product-measure representation of `postPred2nKernel`. -/
@[simp, grind =]
theorem postPred2nKernel_apply (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) [IsMarkovKernel enc] [IsMarkovKernel dec]
    (s s' : Fin n → X × Fin C) (w : We × Wd) :
    postPred2nKernel n enc dec (s, s', w) =
      Measure.pi (fun j ↦
        predKernel enc dec (concat2n (datasetFeatures s) (datasetFeatures s') j, w)) := by
  rw [postPred2nKernel_eq_bind, latent2nKernel_apply]
  symm
  refine Measure.pi_eq fun A hA ↦ ?_
  have hm_dec : Measurable (fun u2n : Fin (2 * n) → U ↦ decVecKernel (2 * n) dec (u2n, w.2)) := by
    fun_prop
  have hm_one : Measurable (fun u : U ↦ dec (u, w.2)) := by fun_prop
  rw [Measure.bind_apply (MeasurableSet.univ_pi hA) hm_dec.aemeasurable]
  simp_rw [decVecKernel_apply, Measure.pi_pi]
  rw [lintegral_fin_prod_pi (2 * n) _ (fun j u ↦ dec (u, w.2) (A j))
    (fun j ↦ (Kernel.measurable_coe dec (hA j)).comp (measurable_id.prodMk measurable_const))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [predKernel_apply, Measure.bind_apply (hA j) hm_one.aemeasurable]

/-- Conditional $2n$-prediction kernel $\tilde{\mathbf{Q}}$ induced by passing $\mathbf{Q}$
through `decVecKernel`. -/
noncomputable def priorPred2nKernel (n : ℕ) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) :
    Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) (Fin (2 * n) → Fin C) :=
  Kernel.snd (priorJoint2nKernel n dec Q)

instance instIsMarkovKernelPriorPred2nKernel (n : ℕ) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsMarkovKernel dec] [IsMarkovKernel Q] :
    IsMarkovKernel (priorPred2nKernel n dec Q) := by
  unfold priorPred2nKernel; infer_instance

/-- Bind representation of `priorPred2nKernel`. -/
@[simp, grind =]
theorem priorPred2nKernel_apply (n : ℕ) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsMarkovKernel dec] [IsMarkovKernel Q] (s s' : Fin n → X × Fin C) (w : We × Wd) :
    priorPred2nKernel n dec Q (s, s', w) =
      (Q (s, s', w.1)).bind (fun u2n ↦ decVecKernel (2 * n) dec (u2n, w.2)) := by
  unfold priorPred2nKernel
  rw [Kernel.snd_apply, priorJoint2nKernel_apply, ← Measure.snd, Measure.snd_compProd]; rfl

/-- Data-processing inequality from latent representations to $2n$-sample predictions. -/
theorem klDiv_postPred2nKernel_priorPred2nKernel_le (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsMarkovKernel enc] [IsMarkovKernel dec] [IsMarkovKernel Q]
    (s s' : Fin n → X × Fin C) (w : We × Wd) :
    klDiv (postPred2nKernel n enc dec (s, s', w)) (priorPred2nKernel n dec Q (s, s', w)) ≤
      klDiv (latent2nKernel n enc (datasetFeatures s, datasetFeatures s', w.1))
        (Q (s, s', w.1)) := by
  unfold postPred2nKernel priorPred2nKernel
  rw [Kernel.snd_apply, Kernel.snd_apply, ← klDiv_postJoint2nKernel_priorJoint2nKernel n enc dec Q]
  exact InformationTheory.klDiv_map_le
    (μ := postJoint2nKernel n enc dec (s, s', w))
    (ν := priorJoint2nKernel n dec Q (s, s', w)) measurable_snd

/-- Symmetry transfer from `Q` to `priorPred2nKernel` under label-preserving permutations. -/
theorem IsSymmetricPrior.map_permVec_priorPred2nKernel
    {Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)}
    (hQ : IsSymmetricPrior Q) (dec : Kernel (U × Wd) (Fin C))
    [IsMarkovKernel dec] [IsMarkovKernel Q]
    (s s' : Fin n → X × Fin C) (w : We × Wd) (π : Equiv.Perm (Fin (2 * n)))
    (hπ : PreservesLabels (datasetLabels s) (datasetLabels s') π) :
    (priorPred2nKernel n dec Q (s, s', w)).map (permVec π) =
      priorPred2nKernel n dec Q (s, s', w) := by
  rw [priorPred2nKernel_apply]
  have hm_dec : Measurable (fun u2n : Fin (2 * n) → U ↦ decVecKernel (2 * n) dec (u2n, w.2)) := by
    fun_prop
  ext A hA
  rw [Measure.map_apply (measurable_permVec π) hA,
    Measure.bind_apply ((measurable_permVec π) hA) hm_dec.aemeasurable]
  have heq : ∀ u2n : Fin (2 * n) → U,
      decVecKernel (2 * n) dec (u2n, w.2) (permVec π ⁻¹' A) =
        decVecKernel (2 * n) dec (permVec π u2n, w.2) A := by
    intro u2n
    rw [← Measure.map_apply (measurable_permVec π) hA, decVecKernel_apply, map_permVec_pi,
      decVecKernel_apply]; rfl
  simp_rw [heq]
  have hm_eval : Measurable (fun u2n : Fin (2 * n) → U ↦ decVecKernel (2 * n) dec (u2n, w.2) A) :=
    (Kernel.measurable_coe (decVecKernel (2 * n) dec) hA).comp
      (measurable_id.prodMk measurable_const)
  rw [← lintegral_map hm_eval (measurable_permVec π), hQ s s' w.1 π hπ,
    ← Measure.bind_apply hA hm_dec.aemeasurable]

/-- Full joint posterior distribution $P_1$. -/
noncomputable def fullLawP1 (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C)) :
    Measure (((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) ×
      ((Fin (2 * n) → U) × (Fin (2 * n) → Fin C))) :=
  baseSS'WLaw μ n alg ⊗ₘ postJoint2nKernel n enc dec

theorem fullLawP1_def (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C)) :
    fullLawP1 μ n alg enc dec = baseSS'WLaw μ n alg ⊗ₘ postJoint2nKernel n enc dec := by rfl

instance instIsProbabilityMeasureFullLawP1 (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec] :
    IsProbabilityMeasure (fullLawP1 μ n alg enc dec) := by
  rw [fullLawP1_def]; infer_instance

/-- Full joint prior-induced distribution $P_2$. -/
noncomputable def fullLawP2 (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) :
    Measure (((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) ×
      ((Fin (2 * n) → U) × (Fin (2 * n) → Fin C))) :=
  baseSS'WLaw μ n alg ⊗ₘ priorJoint2nKernel n dec Q

theorem fullLawP2_def (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) :
    fullLawP2 μ n alg dec Q = baseSS'WLaw μ n alg ⊗ₘ priorJoint2nKernel n dec Q := by rfl

instance instIsProbabilityMeasureFullLawP2 (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel dec] [IsMarkovKernel Q] :
    IsProbabilityMeasure (fullLawP2 μ n alg dec Q) := by
  rw [fullLawP2_def]; infer_instance

/-- Prediction-marginalized joint posterior law $(S, S', W, \hat{\mathbf{Y}}, \hat{\mathbf{Y}}')$
under $P_1$. -/
noncomputable def predLawP1 (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C)) :
    Measure (((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) × (Fin (2 * n) → Fin C)) :=
  baseSS'WLaw μ n alg ⊗ₘ postPred2nKernel n enc dec

theorem predLawP1_def (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C)) :
    predLawP1 μ n alg enc dec = baseSS'WLaw μ n alg ⊗ₘ postPred2nKernel n enc dec := by rfl

instance instIsProbabilityMeasurePredLawP1 (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec] :
    IsProbabilityMeasure (predLawP1 μ n alg enc dec) := by
  rw [predLawP1_def]; infer_instance

/-- Prediction-marginalized joint prior-induced law $(S, S', W, \hat{\mathbf{Y}},
\hat{\mathbf{Y}}')$ under $P_2$. -/
noncomputable def predLawP2 (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) :
    Measure (((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) × (Fin (2 * n) → Fin C)) :=
  baseSS'WLaw μ n alg ⊗ₘ priorPred2nKernel n dec Q

theorem predLawP2_def (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) :
    predLawP2 μ n alg dec Q = baseSS'WLaw μ n alg ⊗ₘ priorPred2nKernel n dec Q := by rfl

instance instIsProbabilityMeasurePredLawP2 (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel dec] [IsMarkovKernel Q] :
    IsProbabilityMeasure (predLawP2 μ n alg dec Q) := by
  rw [predLawP2_def]; infer_instance

/-- Extended-nonnegative minimum description length $\mathrm{MDL}(\mathbf{Q})$. -/
noncomputable def mdlENNReal (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (enc : Kernel (X × We) U)
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) : ℝ≥0∞ :=
  ∫⁻ p, klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
    (Q (p.1, p.2.1, p.2.2.1)) ∂(baseSS'WLaw μ n alg)

theorem mdlENNReal_def (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (enc : Kernel (X × We) U)
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) :
    mdlENNReal μ n alg enc Q =
      ∫⁻ p, klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
        (Q (p.1, p.2.1, p.2.2.1)) ∂(baseSS'WLaw μ n alg) := by rfl

/-- Real-valued minimum description length `(mdlENNReal μ n alg enc Q).toReal`. -/
noncomputable def mdl (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (enc : Kernel (X × We) U)
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) : ℝ :=
  (mdlENNReal μ n alg enc Q).toReal

theorem mdl_def (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (enc : Kernel (X × We) U)
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) :
    mdl μ n alg enc Q = (mdlENNReal μ n alg enc Q).toReal := by rfl

theorem mdl_nonneg (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (enc : Kernel (X × We) U)
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U)) :
    0 ≤ mdl μ n alg enc Q :=
  ENNReal.toReal_nonneg

private theorem countablyGenerated_finPi [MeasurableSpace.CountablyGenerated U] :
    ∀ m : ℕ, MeasurableSpace.CountablyGenerated (Fin m → U)
  | 0 => inferInstance
  | m + 1 => by
      have : MeasurableSpace.CountablyGenerated (Fin m → U) := countablyGenerated_finPi m
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ U) 0
      have hcomap := MeasurableSpace.CountablyGenerated.comap (α := Fin (m + 1) → U) e
      rwa [e.measurableEmbedding.comap_eq] at hcomap

/-- Exact KL chain-rule identity $D_{\mathrm{KL}}(P_1 \| P_2) = \mathrm{MDL}(\mathbf{Q})$ on
countably generated latent spaces. -/
theorem klDiv_fullLawP1_fullLawP2 [MeasurableSpace.CountablyGenerated U]
    (μ : Measure (X × Fin C)) (n : ℕ) (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q] :
    klDiv (fullLawP1 μ n alg enc dec) (fullLawP2 μ n alg dec Q) =
      mdlENNReal μ n alg enc Q := by
  have : MeasurableSpace.CountablyGenerated (Fin (2 * n) → U) :=
    countablyGenerated_finPi (U := U) (2 * n)
  rw [fullLawP1_def, fullLawP2_def, TauCeti.klDiv_compProd_right, mdlENNReal_def]
  exact lintegral_congr fun p ↦ klDiv_postJoint2nKernel_priorJoint2nKernel n enc dec Q
    p.1 p.2.1 p.2.2

/-- Prediction-level KL upper bound $D_{\mathrm{KL}}(P_{1,\hat{\mathbf{Y}}} \|
P_{2,\hat{\mathbf{Y}}}) \le \mathrm{MDL}(\mathbf{Q})$ on arbitrary measurable latent spaces. -/
theorem klDiv_predLawP1_predLawP2_le (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q] :
    klDiv (predLawP1 μ n alg enc dec) (predLawP2 μ n alg dec Q) ≤
      mdlENNReal μ n alg enc Q := by
  rw [predLawP1_def, predLawP2_def, TauCeti.klDiv_compProd_right, mdlENNReal_def]
  exact lintegral_mono fun p ↦ klDiv_postPred2nKernel_priorPred2nKernel_le n enc dec Q
    p.1 p.2.1 p.2.2

end SymmetricPriorsAndMDL

/-! ### 5. Binary Entropy, $h_D$, $h_C$, Label-Shift Envelope, and $h_D^{-1}$ -/

section EntropyDefs

/-- Base-$2$ binary Shannon entropy $h_b(x) = (-x \ln x - (1 - x) \ln(1 - x)) / \ln 2$. -/
noncomputable def binEntropy2 (x : ℝ) : ℝ :=
  Real.binEntropy x / Real.log 2

theorem binEntropy2_def (x : ℝ) : binEntropy2 x = Real.binEntropy x / Real.log 2 := by rfl

@[simp, grind =]
theorem binEntropy2_zero : binEntropy2 0 = 0 := by simp [binEntropy2_def]

@[simp, grind =]
theorem binEntropy2_one : binEntropy2 1 = 0 := by simp [binEntropy2_def]

@[grind =]
theorem binEntropy2_half : binEntropy2 (1 / 2) = 1 := by
  rw [binEntropy2_def, one_div, Real.binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne']

@[simp, grind =]
theorem binEntropy2_two_inv : binEntropy2 2⁻¹ = 1 := by simpa [one_div] using binEntropy2_half

theorem binEntropy2_one_sub (x : ℝ) : binEntropy2 (1 - x) = binEntropy2 x := by
  simp [binEntropy2_def, Real.binEntropy_one_sub]

/-- Twice the base-$2$ binary Jensen-Shannon divergence
$h_D(x_1, x_2) = 2 h_b((x_1 + x_2)/2) - h_b(x_1) - h_b(x_2)$. -/
noncomputable def hD (x₁ x₂ : ℝ) : ℝ :=
  2 * binEntropy2 ((x₁ + x₂) / 2) - binEntropy2 x₁ - binEntropy2 x₂

theorem hD_def (x₁ x₂ : ℝ) :
    hD x₁ x₂ = 2 * binEntropy2 ((x₁ + x₂) / 2) - binEntropy2 x₁ - binEntropy2 x₂ := by rfl

@[simp, grind =]
theorem hD_self (x : ℝ) : hD x x = 0 := by
  rw [hD_def, add_self_div_two]; ring

theorem hD_comm (x₁ x₂ : ℝ) : hD x₁ x₂ = hD x₂ x₁ := by
  rw [hD_def, hD_def, add_comm x₁ x₂]; ring

/-- Label-shift entropy variation envelope $h_C(x_1, x_2; \varepsilon) = \sup_{\varepsilon'}
\{h_b(x_{1\wedge 2} + \varepsilon') - h_b(x_{1\wedge 2}) + h_b(x_{1\vee 2} - \varepsilon') -
h_b(x_{1\vee 2})\}$ over $[0, \min(\varepsilon, (x_{1\vee 2} - x_{1\wedge 2})/2)]$. -/
noncomputable def hC (x₁ x₂ ε : ℝ) : ℝ :=
  sSup ((fun ε' ↦
      binEntropy2 (min x₁ x₂ + ε') - binEntropy2 (min x₁ x₂) +
      binEntropy2 (max x₁ x₂ - ε') - binEntropy2 (max x₁ x₂)) ''
    Set.Icc 0 (min ε ((max x₁ x₂ - min x₁ x₂) / 2)))

theorem hC_def (x₁ x₂ ε : ℝ) :
    hC x₁ x₂ ε =
      sSup ((fun ε' ↦
          binEntropy2 (min x₁ x₂ + ε') - binEntropy2 (min x₁ x₂) +
          binEntropy2 (max x₁ x₂ - ε') - binEntropy2 (max x₁ x₂)) ''
        Set.Icc 0 (min ε ((max x₁ x₂ - min x₁ x₂) / 2))) := by rfl

/-- Empirical label-shift penalty $h_{\mathbf{y}, \mathbf{y}', \hat{\mathbf{y}}, \hat{\mathbf{y}}'}
(\varepsilon) = h_C(\hat{\mathcal{L}}(\mathbf{y}, \hat{\mathbf{y}}),
\hat{\mathcal{L}}(\mathbf{y}', \hat{\mathbf{y}}'); \varepsilon)$. -/
noncomputable def hLabelShift {n C : ℕ} (y y' yHat yHat' : Fin n → Fin C) (ε : ℝ) : ℝ :=
  hC (empZeroOneLoss y yHat) (empZeroOneLoss y' yHat') ε

theorem hLabelShift_def {n C : ℕ} (y y' yHat yHat' : Fin n → Fin C) (ε : ℝ) :
    hLabelShift y y' yHat yHat' ε = hC (empZeroOneLoss y yHat) (empZeroOneLoss y' yHat') ε := by
  rfl

/-- Upper inverse $h_D^{-1}(y \mid x_2) = \sup\{x_1 \in [0, 1] \mid h_D(x_1, x_2) \le y\}$. -/
noncomputable def hDInv (y x₂ : ℝ) : ℝ :=
  sSup {x₁ ∈ Set.Icc (0 : ℝ) 1 | hD x₁ x₂ ≤ y}

theorem hDInv_def (y x₂ : ℝ) :
    hDInv y x₂ = sSup {x₁ ∈ Set.Icc (0 : ℝ) 1 | hD x₁ x₂ ≤ y} := by rfl

end EntropyDefs

end Papers.arxiv_2502_15540
