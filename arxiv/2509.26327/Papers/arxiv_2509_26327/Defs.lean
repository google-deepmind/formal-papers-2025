module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Westphal, Stephen Hailes, Mirco
   Musolesi, "A Generalized Information Bottleneck Theory of Deep Learning", arXiv:2509.26327
   (v3), https://arxiv.org/abs/2509.26327v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck.GeneralizedBottleneck
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

/-!
# Generalized Information Bottleneck: Core Definitions

This module defines the information-theoretic objectives, synergy decompositions, and pointwise
mutual information (PMI) reweighting introduced in:
Charles Westphal, Stephen Hailes, and Mirco Musolesi,
*A Generalized Information Bottleneck Theory of Deep Learning*, `arXiv:2509.26327v3` (2026).

## Main declarations

- `ibObjectiveReal`, `ibObjectiveEReal`: the standard Information Bottleneck (IB) Lagrangian
  objective $I(\mathcal{T}; Y) - \beta^{-1} I(\mathcal{X}; \mathcal{T})$ (Section 1, Eq. 1).
- `featureSynergyReal`, `featureSynergyEReal`: the feature-wise synergy measure
  $\mathrm{Syn}(\mathcal{X} \to Y) = I(\mathcal{X}; Y) -
  \frac{1}{N} \sum_{i=1}^N (I(\mathcal{X}^{-i}; Y) + I(X^i; Y))$ for $N = n + 1$
  (Section 2, Eq. 2).
- `bivariateSynergyReal`: the bivariate interaction-information synergy
  $I(s(\mathcal{X}, \varepsilon); (\mathcal{X}, \varepsilon)) -
  I(s(\mathcal{X}, \varepsilon); \varepsilon) - I(s(\mathcal{X}, \varepsilon); \mathcal{X})$
  used to compare functions of input and noise (Section 3.1.1, Eq. 3).
- `augSynergyRatioReal`: the augmentation synergy ratio
  $I(f(X, \varepsilon); \varepsilon \mid X) / I(f(X, \varepsilon); (X, \varepsilon))$
  (Section 3.1.2, Appendix E.2).
- `pmiWeight`: the pointwise mutual information likelihood-ratio weight
  $P(z, y) / (P(z) P(y))$ defining the reweighted table $Q(Z, Y)$ (Section 3.2).
- `gibObjectiveReal`, `gibObjectiveEReal`: the Generalized Information Bottleneck (GIB)
  objective $I(Z; Y) - \frac{1}{2 \beta N} \sum_{i=1}^N (I(\mathcal{X}^{-i}; Q) + I(X^i; Q))$
  for $N = n + 1$ (Section 3.2, Eq. 5; Appendix C, Theorem 2; Appendix D, Theorem 3).
- `svwSynergyReal`, `svwObjectiveReal`: the sum-versus-whole synergy baseline
  $\mathrm{Syn}_{\mathrm{SVW}}(\mathcal{X} \to Y) = I(\mathcal{X}; Y) - \sum_{i=1}^N I(X^i; Y)$
  and objective $\mathcal{L}_{\mathrm{SVW}}$ (Appendix H, Eq. 17), together with the exact
  comparison identities `featureSynergyReal_sub_svwSynergyReal` and
  `gibObjectiveReal_sub_svwObjectiveReal`.

## Source correspondence

- `main_paper2.tex` lines 111–113 (Eq. 1): `ibObjectiveReal`, `ibObjectiveEReal`.
- `main_paper2.tex` lines 144–146 (Eq. 2): `featureSynergyReal`, `featureSynergyEReal`.
- `main_paper2.tex` lines 163–178 (Eqs. 3–4): `bivariateSynergyReal`.
- `main_paper2.tex` lines 183–185, 503: `augSynergyRatioReal`.
- `main_paper2.tex` lines 190–193 (Eq. 5): `pmiWeight`, `gibObjectiveReal`, `gibObjectiveEReal`.
- `main_paper2.tex` lines 289–326 (Appendix A, Table 1): notation conventions.
- `main_paper2.tex` lines 681–684 (Appendix H, Eq. 17): `svwSynergyReal`, `svwObjectiveReal`,
  `featureSynergyReal_sub_svwSynergyReal`, `gibObjectiveReal_sub_svwObjectiveReal`.

## Formalization notes

- In `main_paper2.tex` line 190, the PMI-reweighted table $Q(Z, Y) = P(Z, Y) / (P(Z) P(Y))$ is
  described as a probability distribution from which a random variable $Q$ is sampled; in general
  its entries sum to $\sum_{z, y} P(z, y) / (P(z) P(y))$, which equals
  $\sum_{y \in \mathrm{supp}(P_Y)} P_Y(\{y\})^{-1}$ rather than $1$ when $Z = Y$
  (`sum_pmiWeight_diagonal`, with concrete fair-Bernoulli witness
  `sum_pmiWeight_diagonalBoolMeasure` yielding $4 \neq 1$).
-/

public section

namespace Papers.arxiv_2509_26327

open MeasureTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

section Objectives

variable {Ω ι τ η ζ κ : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSpace τ]
  [MeasurableSpace η] [MeasurableSpace ζ] [MeasurableSpace κ]

/-- The real-valued standard Information Bottleneck (IB) Lagrangian objective
$I(\mathcal{T}; Y) - \beta^{-1} I(\mathcal{X}; \mathcal{T})$ (Section 1, Eq. 1). -/
public noncomputable abbrev ibObjectiveReal
    (X : Ω → ι) (T : Ω → τ) (Y : Ω → η) (P : Measure Ω) (β : ℝ) : ℝ :=
  PaperLib.InformationTheory.ibObjectiveReal X T Y P β

/-- Unfolding lemma for `ibObjectiveReal`. -/
lemma ibObjectiveReal_def (X : Ω → ι) (T : Ω → τ) (Y : Ω → η) (P : Measure Ω) (β : ℝ) :
    ibObjectiveReal X T Y P β =
      (mutualInfoRV T Y P).toReal - β⁻¹ * (mutualInfoRV X T P).toReal :=
  PaperLib.InformationTheory.ibObjectiveReal_def X T Y P β

/-- The extended-real standard Information Bottleneck (IB) Lagrangian objective
$I(\mathcal{T}; Y) - \beta^{-1} I(\mathcal{X}; \mathcal{T}) \in \overline{\mathbb{R}}$. -/
public noncomputable abbrev ibObjectiveEReal
    (X : Ω → ι) (T : Ω → τ) (Y : Ω → η) (P : Measure Ω) (β : ℝ≥0∞) : EReal :=
  PaperLib.InformationTheory.ibObjectiveEReal X T Y P β

/-- Unfolding lemma for `ibObjectiveEReal`. -/
lemma ibObjectiveEReal_def (X : Ω → ι) (T : Ω → τ) (Y : Ω → η) (P : Measure Ω) (β : ℝ≥0∞) :
    ibObjectiveEReal X T Y P β =
      (mutualInfoRV T Y P : EReal) - (β⁻¹ : EReal) * (mutualInfoRV X T P : EReal) :=
  PaperLib.InformationTheory.ibObjectiveEReal_def X T Y P β

/-- The real-valued feature-wise synergy of an $N$-feature vector $\mathcal{X} = (X^1, \dots, X^N)$
with $N = n + 1$ with respect to a target $Y$:
$\mathrm{Syn}(\mathcal{X} \to Y) = I(\mathcal{X}; Y) -
\frac{1}{N} \sum_{i=1}^N (I(\mathcal{X}^{-i}; Y) + I(X^i; Y))$ (Section 2, Eq. 2). -/
public noncomputable abbrev featureSynergyReal
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Y : Ω → η) (P : Measure Ω) : ℝ :=
  PaperLib.InformationTheory.featureSynergyReal X Y P

/-- Unfolding lemma for `featureSynergyReal`. -/
lemma featureSynergyReal_def
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Y : Ω → η) (P : Measure Ω) :
    featureSynergyReal X Y P =
      (mutualInfoRV (fun ω i ↦ X i ω) Y P).toReal -
        (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Y P).toReal +
            (mutualInfoRV (X i) Y P).toReal) :=
  PaperLib.InformationTheory.featureSynergyReal_def X Y P

/-- The extended-real feature-wise synergy of an $(n + 1)$-feature vector $\mathcal{X}$
with respect to a target $Y$. -/
public noncomputable abbrev featureSynergyEReal
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Y : Ω → η) (P : Measure Ω) : EReal :=
  PaperLib.InformationTheory.featureSynergyEReal X Y P

/-- Unfolding lemma for `featureSynergyEReal`. -/
lemma featureSynergyEReal_def
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Y : Ω → η) (P : Measure Ω) :
    featureSynergyEReal X Y P =
      (mutualInfoRV (fun ω i ↦ X i ω) Y P : EReal) -
        (((n + 1 : ℝ≥0∞)⁻¹ : ℝ≥0∞) : EReal) * ∑ i : Fin (n + 1),
          ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Y P : EReal) +
            (mutualInfoRV (X i) Y P : EReal)) :=
  PaperLib.InformationTheory.featureSynergyEReal_def X Y P

/-- Bivariate interaction-information synergy of a function $s(\mathcal{X}, \varepsilon)$ with
respect to input $\mathcal{X}$ and noise $\varepsilon$:
$I(s(\mathcal{X}, \varepsilon); (\mathcal{X}, \varepsilon)) -
I(s(\mathcal{X}, \varepsilon); \varepsilon) - I(s(\mathcal{X}, \varepsilon); \mathcal{X})$
(Section 3.1.1, Eq. 3). -/
noncomputable def bivariateSynergyReal
    {ε γ : Type*} [MeasurableSpace ε] [MeasurableSpace γ]
    (s : ι × ε → γ) (X : Ω → ι) (E : Ω → ε) (P : Measure Ω) : ℝ :=
  (mutualInfoRV (fun ω ↦ s (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P).toReal -
    (mutualInfoRV (fun ω ↦ s (X ω, E ω)) E P).toReal -
    (mutualInfoRV (fun ω ↦ s (X ω, E ω)) X P).toReal

/-- Unfolding lemma for `bivariateSynergyReal`. -/
lemma bivariateSynergyReal_def
    {ε γ : Type*} [MeasurableSpace ε] [MeasurableSpace γ]
    (s : ι × ε → γ) (X : Ω → ι) (E : Ω → ε) (P : Measure Ω) :
    bivariateSynergyReal s X E P =
      (mutualInfoRV (fun ω ↦ s (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P).toReal -
        (mutualInfoRV (fun ω ↦ s (X ω, E ω)) E P).toReal -
        (mutualInfoRV (fun ω ↦ s (X ω, E ω)) X P).toReal := by
  unfold bivariateSynergyReal
  rfl

/-- The augmentation synergy ratio
$I(f(X, \varepsilon); \varepsilon \mid X) / I(f(X, \varepsilon); (X, \varepsilon))$
measuring the proportion of output information attributable to joint interaction between input
$X$ and augmentation noise $\varepsilon$ (Section 3.1.2, Appendix E.2). -/
noncomputable def augSynergyRatioReal
    {ε γ : Type*} [MeasurableSpace ε] [StandardBorelSpace ε] [Nonempty ε]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    (f : ι × ε → γ) (X : Ω → ι) (E : Ω → ε) (P : Measure Ω) [IsFiniteMeasure P] : ℝ :=
  (condMutualInfoRV (fun ω ↦ f (X ω, E ω)) E X P).toReal /
    (mutualInfoRV (fun ω ↦ f (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P).toReal

/-- Unfolding lemma for `augSynergyRatioReal`. -/
lemma augSynergyRatioReal_def
    {ε γ : Type*} [MeasurableSpace ε] [StandardBorelSpace ε] [Nonempty ε]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    (f : ι × ε → γ) (X : Ω → ι) (E : Ω → ε) (P : Measure Ω) [IsFiniteMeasure P] :
    augSynergyRatioReal f X E P =
      (condMutualInfoRV (fun ω ↦ f (X ω, E ω)) E X P).toReal /
        (mutualInfoRV (fun ω ↦ f (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P).toReal := by
  unfold augSynergyRatioReal
  rfl

/-- The pointwise mutual information (PMI) likelihood-ratio weight
$Q(z, y) = P(z, y) / (P(z) P(y))$ for a joint measure $\rho$ on $\zeta \times \eta$
(Section 3.2). -/
noncomputable def pmiWeight (ρ : Measure (ζ × η)) (z : ζ) (y : η) : ℝ :=
  ρ.real {(z, y)} / (ρ.fst.real {z} * ρ.snd.real {y})

/-- Unfolding lemma for `pmiWeight`. -/
lemma pmiWeight_def (ρ : Measure (ζ × η)) (z : ζ) (y : η) :
    pmiWeight ρ z y = ρ.real {(z, y)} / (ρ.fst.real {z} * ρ.snd.real {y}) := by
  unfold pmiWeight
  rfl

/-- The PMI likelihood-ratio weight is always non-negative. -/
theorem pmiWeight_nonneg (ρ : Measure (ζ × η)) (z : ζ) (y : η) :
    0 ≤ pmiWeight ρ z y := by
  rw [pmiWeight_def]
  exact div_nonneg measureReal_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)

/-- When $Z = Y$ almost surely under a finite joint distribution $\rho$ on a finite alphabet
(represented by the diagonal pushforward $\rho = \mu.\mathrm{map}(\lambda y \mapsto (y, y))$),
the unnormalized PMI weights $P(z, y) / (P(z) P(y))$ sum to
$\sum_{y \in \mathrm{supp}(\mu)} \mu(\{y\})^{-1}$ rather than $1$. -/
theorem sum_pmiWeight_diagonal {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] :
    ∑ z : α, ∑ y : α, pmiWeight (μ.map fun a ↦ (a, a)) z y =
      ∑ y : α, if μ {y} ≠ 0 then (μ.real {y})⁻¹ else 0 := by
  classical
  have hdiag : Measurable (fun a : α ↦ (a, a)) := measurable_id.prodMk measurable_id
  have hfst : (μ.map fun a : α ↦ (a, a)).fst = μ := by
    rw [Measure.fst, Measure.map_map measurable_fst hdiag]
    exact Measure.map_id
  have hsnd : (μ.map fun a : α ↦ (a, a)).snd = μ := by
    rw [Measure.snd, Measure.map_map measurable_snd hdiag]
    exact Measure.map_id
  have hcell : ∀ z y : α,
      (μ.map fun a : α ↦ (a, a)).real {(z, y)} = if z = y then μ.real {y} else 0 := by
    intro z y
    rw [Measure.real, Measure.map_apply hdiag (measurableSet_singleton (z, y))]
    have hpre : (fun a : α ↦ (a, a)) ⁻¹' {(z, y)} = if z = y then {y} else ∅ := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      split_ifs with hzy
      · subst hzy
        simp
      · simp only [Set.mem_empty_iff_false, iff_false, not_and]
        intro haz hay
        exact hzy (haz.symm.trans hay)
    rw [hpre]
    split_ifs <;> simp [Measure.real]
  simp_rw [pmiWeight_def, hfst, hsnd, hcell]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_eq_single z]
  · simp only [↓reduceIte]
    by_cases hz : μ {z} = 0
    · simp [hz, Measure.real]
    · have hzreal : μ.real {z} ≠ 0 := by
        rw [Measure.real, ENNReal.toReal_ne_zero]
        exact ⟨hz, measure_ne_top μ {z}⟩
      simp only [ne_eq, hz, not_false_eq_true, ↓reduceIte]
      field_simp [hzreal]
  · intro y _ hyz
    simp [Ne.symm hyz]
  · intro hzmem
    exact absurd (Finset.mem_univ z) hzmem

/-- Concrete counterexample for the unnormalized PMI-reweighted table
$Q(z, y) = P(z, y) / (P(z) P(y))$ (Section 3.2, `main_paper2.tex:190`): on a fair Bernoulli
variable with $Z = Y$ (`diagonalBoolMeasure`), the entries sum to $4 \neq 1$, so $Q$ is not a
probability distribution without renormalization. -/
theorem sum_pmiWeight_diagonalBoolMeasure :
    ∑ z : Bool, ∑ y : Bool, pmiWeight diagonalBoolMeasure z y = 4 ∧
      (∑ z : Bool, ∑ y : Bool, pmiWeight diagonalBoolMeasure z y) ≠ 1 := by
  have hsum : ∑ z : Bool, ∑ y : Bool, pmiWeight diagonalBoolMeasure z y = 4 := by
    rw [diagonalBoolMeasure_def, sum_pmiWeight_diagonal uniformBoolMeasure]
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, Measure.real, uniformBoolMeasure_singleton,
      ne_eq, ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, ↓reduceIte, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, inv_inv]
    norm_num
  exact ⟨hsum, by rw [hsum]; norm_num⟩

/-- The real-valued Generalized Information Bottleneck (GIB) objective
$I(Z; Y) - \frac{1}{2 \beta N} \sum_{i=1}^N (I(\mathcal{X}^{-i}; Q) + I(X^i; Q))$
for $N = n + 1$ features (Section 3.2, Eq. 5). -/
public noncomputable abbrev gibObjectiveReal
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ)
    (P : Measure Ω) (β : ℝ) : ℝ :=
  PaperLib.InformationTheory.gibObjectiveReal X Z Y Q P β

/-- Unfolding lemma for `gibObjectiveReal`. -/
lemma gibObjectiveReal_def
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ)
    (P : Measure Ω) (β : ℝ) :
    gibObjectiveReal X Z Y Q P β =
      (mutualInfoRV Z Y P).toReal -
        (2 * β * (n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1),
          ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P).toReal +
            (mutualInfoRV (X i) Q P).toReal) :=
  PaperLib.InformationTheory.gibObjectiveReal_def X Z Y Q P β

/-- The extended-real Generalized Information Bottleneck (GIB) functional
$\mathcal{J}_\beta = I(Z; Y) - \frac{1}{2 \beta N} \sum_{i=1}^N
(I(\mathcal{X}^{-i}; Q) + I(X^i; Q)) \in \overline{\mathbb{R}}$
for $N = n + 1$ and $\beta \in (0, \infty]$ (Appendix C, Theorem 2; Appendix D, Theorem 3). -/
public noncomputable abbrev gibObjectiveEReal
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ)
    (P : Measure Ω) (β : ℝ≥0∞) : EReal :=
  PaperLib.InformationTheory.gibObjectiveEReal X Z Y Q P β

/-- Unfolding lemma for `gibObjectiveEReal`. -/
lemma gibObjectiveEReal_def
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ)
    (P : Measure Ω) (β : ℝ≥0∞) :
    gibObjectiveEReal X Z Y Q P β =
      (mutualInfoRV Z Y P : EReal) -
        (((2 * β * (n + 1 : ℝ≥0∞))⁻¹ : ℝ≥0∞) : EReal) * ∑ i : Fin (n + 1),
          ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P : EReal) +
            (mutualInfoRV (X i) Q P : EReal)) :=
  PaperLib.InformationTheory.gibObjectiveEReal_def X Z Y Q P β

/-- At $\beta = \infty$ (`⊤`), the penalty term of `gibObjectiveEReal` vanishes and
$\mathcal{J}_\infty = I(Z; Y)$ (Appendix C, Theorem 2). -/
theorem gibObjectiveEReal_top
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ) (P : Measure Ω) :
    gibObjectiveEReal X Z Y Q P ⊤ = (mutualInfoRV Z Y P : EReal) :=
  PaperLib.InformationTheory.gibObjectiveEReal_top X Z Y Q P

/-- The real-valued sum-versus-whole synergy baseline
$\mathrm{Syn}_{\mathrm{SVW}}(\mathcal{X} \to Y) = I(\mathcal{X}; Y) - \sum_{i=1}^N I(X^i; Y)$
for $N = n + 1$ (Appendix H). -/
public noncomputable abbrev svwSynergyReal
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Y : Ω → η) (P : Measure Ω) : ℝ :=
  PaperLib.InformationTheory.svwSynergyReal X Y P

/-- Unfolding lemma for `svwSynergyReal`. -/
lemma svwSynergyReal_def
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Y : Ω → η) (P : Measure Ω) :
    svwSynergyReal X Y P =
      (mutualInfoRV (fun ω i ↦ X i ω) Y P).toReal -
        ∑ i : Fin (n + 1), (mutualInfoRV (X i) Y P).toReal :=
  PaperLib.InformationTheory.svwSynergyReal_def X Y P

/-- The real-valued sum-versus-whole bottleneck objective
$\mathcal{L}_{\mathrm{SVW}} = I(Z; Y) - \beta^{-1} \sum_{i=1}^N I(X^i; Q)$
for $N = n + 1$ (Appendix H, Eq. 17). -/
public noncomputable abbrev svwObjectiveReal
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ)
    (P : Measure Ω) (β : ℝ) : ℝ :=
  PaperLib.InformationTheory.svwObjectiveReal X Z Y Q P β

/-- Unfolding lemma for `svwObjectiveReal`. -/
lemma svwObjectiveReal_def
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ)
    (P : Measure Ω) (β : ℝ) :
    svwObjectiveReal X Z Y Q P β =
      (mutualInfoRV Z Y P).toReal - β⁻¹ * ∑ i : Fin (n + 1), (mutualInfoRV (X i) Q P).toReal :=
  PaperLib.InformationTheory.svwObjectiveReal_def X Z Y Q P β

/-- For a single feature ($N = 1$), feature-wise synergy vanishes identically:
$\mathrm{Syn}((X^0) \to Y) = 0$. -/
theorem featureSynergyReal_one
    {α : Fin 1 → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin 1, Ω → α i) (Y : Ω → η) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable (X 0) P) (hY : AEMeasurable Y P) :
    featureSynergyReal X Y P = 0 :=
  PaperLib.InformationTheory.featureSynergyReal_one hX hY

/-- For two features ($N = 2$), feature-wise synergy reduces to the interaction information
$\mathrm{Syn}((X^0, X^1) \to Y) = I((X^0, X^1); Y) - I(X^0; Y) - I(X^1; Y)$, matching
Section 2 and Section 3.1.1 (Eq. 3). -/
theorem featureSynergyReal_two
    {α : Fin 2 → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin 2, Ω → α i) (Y : Ω → η) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y P) :
    featureSynergyReal X Y P =
      (mutualInfoRV (fun ω ↦ (X 0 ω, X 1 ω)) Y P).toReal -
        (mutualInfoRV (X 0) Y P).toReal - (mutualInfoRV (X 1) Y P).toReal :=
  PaperLib.InformationTheory.featureSynergyReal_two hX hY

/-- Exact difference between feature-wise synergy $\mathrm{Syn}(\mathcal{X} \to Y)$ and
sum-versus-whole synergy $\mathrm{Syn}_{\mathrm{SVW}}(\mathcal{X} \to Y)$ (Appendix H) for
$N = n + 1$ features. -/
theorem featureSynergyReal_sub_svwSynergyReal
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Y : Ω → η) (P : Measure Ω) :
    featureSynergyReal X Y P - svwSynergyReal X Y P =
      (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
        ((n : ℝ) * (mutualInfoRV (X i) Y P).toReal -
          (mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Y P).toReal) :=
  PaperLib.InformationTheory.featureSynergyReal_sub_svwSynergyReal X Y P

/-- Exact difference between the GIB objective $\mathcal{L}_{\mathrm{GIB}}$ and the
sum-versus-whole bottleneck objective $\mathcal{L}_{\mathrm{SVW}}$ (Appendix H, Eq. 17) for
$N = n + 1$ features. -/
theorem gibObjectiveReal_sub_svwObjectiveReal
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ)
    (P : Measure Ω) (β : ℝ) :
    gibObjectiveReal X Z Y Q P β - svwObjectiveReal X Z Y Q P β =
      (2 * β * (n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1),
        ((2 * (n : ℝ) + 1) * (mutualInfoRV (X i) Q P).toReal -
          (mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P).toReal) :=
  PaperLib.InformationTheory.gibObjectiveReal_sub_svwObjectiveReal X Z Y Q P β

end Objectives

end Papers.arxiv_2509_26327
