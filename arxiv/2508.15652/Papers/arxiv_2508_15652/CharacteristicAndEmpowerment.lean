module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ardian Selmonaj, Miroslav Strupl, Oleg
   Szehr, Alessandro Antonucci, "Understanding Action Effects through Instrumental Empowerment
   in Multi-Agent Reinforcement Learning", arXiv:2508.15652 (v2),
   https://arxiv.org/abs/2508.15652. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2508_15652.ActionAttribution
public import Papers.arxiv_2508_15652.GameModel

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Characteristic Functions, Instrumental Empowerment, and Main Propositions

Formalizes Sections 4.3, 4.4, and Appendix B of Selmonaj, Štrupl, Szehr, and Antonucci
(`arXiv:2508.15652v2`):
- Value-based characteristic function $\nu_v$ (`charValue`).
- Base-2 Shannon entropy (`InformationTheory.pmfEntropyBase 2`), policy peakedness
  $\mathcal{H}$ (`peakedness`), and entropy/peak-based characteristic function $\nu_p$
  (`charPeak`), with non-negativity and upper bound $\log_2 |\mathcal{A}^j|$ (measured in bits).
- Base-2 Jensen–Shannon divergence $\bar{\mathcal{J}}$ (`jsdBase2`),
  similarity $\mathcal{J} = 1 - \bar{\mathcal{J}}$ (`jsSimilarity`), and consensus/dissimilarity
  characteristic functions $\nu_{co}, \nu_{cs}, \nu_c, \nu_{do}, \nu_{ds}, \nu_d$.
- Expected and sampled advantage functions $\boldsymbol{\Lambda}^j, \hat{\boldsymbol{\Lambda}}^j$
  (`advantage`, `sampledAdvantage`) and Proposition 1 equating
  $\Delta \nu_v$ to the sum of undiscounted sampled advantages.
- Instrumental empowerment $\mathcal{E}^j(s, i)$ (`instrumentalEmpowerment`) and Proposition 2
  relating $\Delta \nu_p$ to pointwise entropy
  reduction, conditional mutual information, and instrumental empowerment.
- Best response (`IsBestResponse`) and Proposition 3 relating
  consensus increase and consensus optimality to best responses.
- Concrete intended-domain lock-and-key witness, Proposition 2 non-vacuity witness, and
  counterexamples documenting the compiled-source discrepancies recorded in
  `README.md#formalization-notes`.

## Main declarations
- `Papers.arxiv_2508_15652.charValue`: Value-based characteristic function $\nu_v$.
- `Papers.arxiv_2508_15652.peakedness`: Policy decision certainty $\mathcal{H}$ (in bits).
- `Papers.arxiv_2508_15652.charPeak`: Peak-based characteristic function $\nu_p$.
- `Papers.arxiv_2508_15652.jsdBase2`, `jsSimilarity`: Base-2 JSD and similarity
  $\mathcal{J}$.
- `Papers.arxiv_2508_15652.charConsensus`, `charDissimilarity`: Consensus functions
  $\nu_c, \nu_d$.
- `Papers.arxiv_2508_15652.marginal_charValue_eq_sum_sampledAdvantage`: Proposition 1.
- `Papers.arxiv_2508_15652.instrumentalEmpowerment`: Instrumental empowerment $\mathcal{E}^j$.
- `Papers.arxiv_2508_15652.expected_marginal_charPeak_eq_sum_mutualInfo`: Proposition 2.
- `Papers.arxiv_2508_15652.isBestResponse_charConsensus_of_maximizes_marginal`: Proposition 3.

## Source correspondence
- `main.tex` Definition 10 (`main.tex:512-517`), Definition 11 (`main.tex:521-527`),
  Definition 12 (`main.tex:542-549`) (Section 4.3).
- `main.tex` Definition 13 (`main.tex:555-560`), Proposition 1 (`main.tex:562-565`),
  Definition 14 (`main.tex:573-577`), Proposition 2 (`main.tex:579-584`),
  Definition 15 (`main.tex:592-595`), Proposition 3 (`main.tex:597-599`), and Appendix B
  (`main.tex:1484-1568`).
- `main.tex` Figure 1 (`main.tex:121-180`, Section 1 lock-and-key witness).
-/

public section

namespace Papers.arxiv_2508_15652

/-- Value-based characteristic function $\nu_v(\mathcal{C}, s) \coloneqq
\sum_{j \in \mathcal{C}} V^j(s)$. -/
def charValue {ι S : Type*} (V : ι → S → ℝ) (C : Finset ι) (s : S) : ℝ :=
  ∑ j ∈ C, V j s

lemma charValue_def {ι S : Type*} (V : ι → S → ℝ) (C : Finset ι) (s : S) :
    charValue V C s = ∑ j ∈ C, V j s := by
  unfold charValue; rfl

@[simp]
theorem charValue_empty {ι S : Type*} (V : ι → S → ℝ) (s : S) :
    charValue V ∅ s = 0 := by
  simp [charValue_def]

@[simp]
theorem charValue_singleton {ι S : Type*} (V : ι → S → ℝ) (j : ι) (s : S) :
    charValue V {j} s = V j s := by
  simp [charValue_def]

/-- Under a centralized critic $V^j = V_0$, $\nu_v(\mathcal{C}, s) = |\mathcal{C}| \cdot V_0(s)$. -/
theorem charValue_centralized {ι S : Type*} (V₀ : S → ℝ) (C : Finset ι) (s : S) :
    charValue (fun _ ↦ V₀) C s = (C.card : ℝ) * V₀ s := by
  simp [charValue_def, nsmul_eq_mul]

/-- Policy peakedness $\mathcal{H}(p) \coloneqq \log_2 |\mathcal{A}| - H_2(p)$ (in bits)
measuring decision certainty relative to the uniform maximum-entropy bound. -/
noncomputable def peakedness {α : Type*} [Fintype α] (p : PMF α) : ℝ :=
  Real.logb 2 (Fintype.card α) - InformationTheory.pmfEntropyBase 2 p

lemma peakedness_def {α : Type*} [Fintype α] (p : PMF α) :
    peakedness p = Real.logb 2 (Fintype.card α) - InformationTheory.pmfEntropyBase 2 p := by
  unfold peakedness; rfl

/-- Non-negativity of peakedness: $0 \le \mathcal{H}(p)$. -/
theorem peakedness_nonneg {α : Type*} [Fintype α] (p : PMF α) :
    0 ≤ peakedness p := by
  rw [peakedness_def, InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat,
    ← InformationTheory.pmfShannonEntropyReal_def]
  simp only [Real.logb, ← sub_div]
  exact div_nonneg (sub_nonneg.mpr (InformationTheory.pmfShannonEntropyReal_le_log_card p))
    (Real.log_nonneg (by norm_num))

/-- Upper bound on peakedness: $\mathcal{H}(p) \le \log_2 |\mathcal{A}|$. -/
theorem peakedness_le_log_card {α : Type*} [Fintype α] (p : PMF α) :
    peakedness p ≤ Real.logb 2 (Fintype.card α) := by
  rw [peakedness_def]
  exact sub_le_self _ (InformationTheory.pmfEntropyBase_nonneg 2 p)

/-- A deterministic (Dirac) policy achieves maximal peakedness $\log_2 |\mathcal{A}|$. -/
@[simp]
theorem peakedness_pure {α : Type*} [Fintype α] (a : α) :
    peakedness (PMF.pure a) = Real.logb 2 (Fintype.card α) := by
  rw [peakedness_def, InformationTheory.pmfEntropyBase_pure, sub_zero]

/-- A uniform policy has zero peakedness. -/
@[simp]
theorem peakedness_uniformFintype (α : Type*) [Fintype α] [Nonempty α] :
    peakedness (PMF.uniformFintype α) = 0 := by
  rw [peakedness_def, InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat,
    ← InformationTheory.pmfShannonEntropyReal_def,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype α)).mpr rfl]
  simp [Real.logb]

/-- Peak-based characteristic function
$\nu_p(\mathcal{C}, s) \coloneqq \sum_{j \in \mathcal{C}} \mathcal{H}(\pi^j(\cdot \mid s))$. -/
noncomputable def charPeak {ι S : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (π : PolicyProfile ι S A) (C : Finset ι) (s : S) : ℝ :=
  ∑ j ∈ C, peakedness (π j s)

lemma charPeak_def {ι S : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (π : PolicyProfile ι S A) (C : Finset ι) (s : S) :
    charPeak π C s = ∑ j ∈ C, peakedness (π j s) := by
  unfold charPeak; rfl

@[simp]
theorem charPeak_empty {ι S : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (π : PolicyProfile ι S A) (s : S) :
    charPeak π ∅ s = 0 := by
  simp [charPeak_def]

/-- Base-2 Jensen–Shannon divergence $\bar{\mathcal{J}}(p \| q) = \mathrm{JSD}(p \| q) / \log 2$
between two PMFs on $\alpha$. -/
noncomputable def jsdBase2 {α : Type*} (p q : PMF α) : ℝ :=
  (@InformationTheory.jensenShannonDiv α ⊤
    (@PMF.toMeasure α ⊤ p) (@PMF.toMeasure α ⊤ q)).toReal / Real.log 2

lemma jsdBase2_def {α : Type*} (p q : PMF α) :
    jsdBase2 p q =
      (@InformationTheory.jensenShannonDiv α ⊤
        (@PMF.toMeasure α ⊤ p) (@PMF.toMeasure α ⊤ q)).toReal / Real.log 2 := by
  unfold jsdBase2; rfl

/-- Non-negativity of base-2 Jensen–Shannon divergence: $0 \le \bar{\mathcal{J}}(p \| q)$. -/
theorem jsdBase2_nonneg {α : Type*} (p q : PMF α) :
    0 ≤ jsdBase2 p q := by
  rw [jsdBase2_def]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num))

/-- Unit upper bound $\bar{\mathcal{J}}(p \| q) \le 1$ for base-2 Jensen–Shannon divergence. -/
theorem jsdBase2_le_one {α : Type*} (p q : PMF α) :
    jsdBase2 p q ≤ 1 := by
  rw [jsdBase2_def]
  let : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hle : InformationTheory.jensenShannonDiv p.toMeasure q.toMeasure ≤
      ENNReal.ofReal (Real.log 2) :=
    InformationTheory.jensenShannonDiv_le_ofReal_log_two
  have htoReal : (InformationTheory.jensenShannonDiv p.toMeasure q.toMeasure).toReal ≤
      Real.log 2 := by
    calc (InformationTheory.jensenShannonDiv p.toMeasure q.toMeasure).toReal
        ≤ (ENNReal.ofReal (Real.log 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = Real.log 2 := ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (div_le_one hlog_pos).mpr htoReal

/-- Symmetry of base-2 Jensen–Shannon divergence: $\bar{\mathcal{J}}(p \| q) =
\bar{\mathcal{J}}(q \| p)$. -/
theorem jsdBase2_comm {α : Type*} (p q : PMF α) :
    jsdBase2 p q = jsdBase2 q p := by
  simp only [jsdBase2_def, InformationTheory.jensenShannonDiv_comm]

/-- Identical distributions have zero Jensen–Shannon divergence. -/
@[simp]
theorem jsdBase2_self {α : Type*} (p : PMF α) :
    jsdBase2 p p = 0 := by
  let : MeasurableSpace α := ⊤
  simp [jsdBase2_def, InformationTheory.jensenShannonDiv_self]

/-- Distributional similarity $\mathcal{J}(p \| q) \coloneqq 1 - \bar{\mathcal{J}}(p \| q)
\in [0, 1]$. -/
noncomputable def jsSimilarity {α : Type*} (p q : PMF α) : ℝ :=
  1 - jsdBase2 p q

lemma jsSimilarity_def {α : Type*} (p q : PMF α) :
    jsSimilarity p q = 1 - jsdBase2 p q := by
  unfold jsSimilarity; rfl

/-- Boundedness of Jensen–Shannon similarity: $\mathcal{J}(p \| q) \in [0, 1]$. -/
theorem jsSimilarity_mem_Icc {α : Type*} (p q : PMF α) :
    jsSimilarity p q ∈ Set.Icc (0 : ℝ) 1 := by
  rw [jsSimilarity_def, Set.mem_Icc]
  exact ⟨sub_nonneg.mpr (jsdBase2_le_one p q), sub_le_self _ (jsdBase2_nonneg p q)⟩

@[simp]
theorem jsSimilarity_self {α : Type*} (p : PMF α) :
    jsSimilarity p p = 1 := by
  simp [jsSimilarity_def]

theorem jsSimilarity_comm {α : Type*} (p q : PMF α) :
    jsSimilarity p q = jsSimilarity q p := by
  simp only [jsSimilarity_def, jsdBase2_comm]

/-- Similarity equals $1$ if and only if the two distributions coincide. -/
theorem jsSimilarity_eq_one_iff {α : Type*} (p q : PMF α) :
    jsSimilarity p q = 1 ↔ p = q := by
  let : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hlog_ne : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [jsSimilarity_def, sub_eq_self, jsdBase2_def, div_eq_zero_iff]
  simp only [hlog_ne, or_false, ENNReal.toReal_eq_zero_iff,
    InformationTheory.jensenShannonDiv_ne_top,
    InformationTheory.jensenShannonDiv_eq_zero_iff]
  exact PMF.toMeasure_injective.eq_iff

/-- Others-consensus characteristic function
$\nu_{co}(\mathcal{C}, s) \coloneqq \sum_{j \in \mathcal{C}}
\mathcal{J}(\pi^i(\cdot \mid s^{(j)}) \| \pi^j(\cdot \mid s^{(j)}))$. -/
noncomputable def charOthersConsensus {ι S S_obs Act : Type*}
    (π : ι → S_obs → PMF Act) (obs : ι → S → S_obs)
    (i : ι) (C : Finset ι) (s : S) : ℝ :=
  ∑ j ∈ C, jsSimilarity (π i (obs j s)) (π j (obs j s))

lemma charOthersConsensus_def {ι S S_obs Act : Type*}
    (π : ι → S_obs → PMF Act) (obs : ι → S → S_obs)
    (i : ι) (C : Finset ι) (s : S) :
    charOthersConsensus π obs i C s =
      ∑ j ∈ C, jsSimilarity (π i (obs j s)) (π j (obs j s)) := by
  unfold charOthersConsensus; rfl

/-- Self-consensus characteristic function
$\nu_{cs}(\mathcal{C}, s) \coloneqq \sum_{j \in \mathcal{C}}
\mathcal{J}(\pi^i(\cdot \mid s^{(i)}) \| \pi^j(\cdot \mid s^{(i)}))$. -/
noncomputable def charSelfConsensus {ι S S_obs Act : Type*}
    (π : ι → S_obs → PMF Act) (obs : ι → S → S_obs)
    (i : ι) (C : Finset ι) (s : S) : ℝ :=
  ∑ j ∈ C, jsSimilarity (π i (obs i s)) (π j (obs i s))

lemma charSelfConsensus_def {ι S S_obs Act : Type*}
    (π : ι → S_obs → PMF Act) (obs : ι → S → S_obs)
    (i : ι) (C : Finset ι) (s : S) :
    charSelfConsensus π obs i C s =
      ∑ j ∈ C, jsSimilarity (π i (obs i s)) (π j (obs i s)) := by
  unfold charSelfConsensus; rfl

/-- Combined consensus characteristic function
$\nu_c(\mathcal{C}, s) \coloneqq \nu_{co}(\mathcal{C}, s) + \nu_{cs}(\mathcal{C}, s)$. -/
noncomputable def charConsensus {ι S S_obs Act : Type*}
    (π : ι → S_obs → PMF Act) (obs : ι → S → S_obs)
    (i : ι) (C : Finset ι) (s : S) : ℝ :=
  charOthersConsensus π obs i C s + charSelfConsensus π obs i C s

lemma charConsensus_def {ι S S_obs Act : Type*}
    (π : ι → S_obs → PMF Act) (obs : ι → S → S_obs)
    (i : ι) (C : Finset ι) (s : S) :
    charConsensus π obs i C s =
      charOthersConsensus π obs i C s + charSelfConsensus π obs i C s := by
  unfold charConsensus; rfl

/-- Others-dissimilarity characteristic function $\nu_{do}$ using $\bar{\mathcal{J}}$. -/
noncomputable def charOthersDissimilarity {ι S S_obs Act : Type*}
    (π : ι → S_obs → PMF Act) (obs : ι → S → S_obs)
    (i : ι) (C : Finset ι) (s : S) : ℝ :=
  ∑ j ∈ C, jsdBase2 (π i (obs j s)) (π j (obs j s))

lemma charOthersDissimilarity_def {ι S S_obs Act : Type*}
    (π : ι → S_obs → PMF Act) (obs : ι → S → S_obs)
    (i : ι) (C : Finset ι) (s : S) :
    charOthersDissimilarity π obs i C s =
      ∑ j ∈ C, jsdBase2 (π i (obs j s)) (π j (obs j s)) := by
  unfold charOthersDissimilarity; rfl

/-- Self-dissimilarity characteristic function $\nu_{ds}$ using $\bar{\mathcal{J}}$. -/
noncomputable def charSelfDissimilarity {ι S S_obs Act : Type*}
    (π : ι → S_obs → PMF Act) (obs : ι → S → S_obs)
    (i : ι) (C : Finset ι) (s : S) : ℝ :=
  ∑ j ∈ C, jsdBase2 (π i (obs i s)) (π j (obs i s))

lemma charSelfDissimilarity_def {ι S S_obs Act : Type*}
    (π : ι → S_obs → PMF Act) (obs : ι → S → S_obs)
    (i : ι) (C : Finset ι) (s : S) :
    charSelfDissimilarity π obs i C s =
      ∑ j ∈ C, jsdBase2 (π i (obs i s)) (π j (obs i s)) := by
  unfold charSelfDissimilarity; rfl

/-- Combined dissimilarity characteristic function $\nu_d = \nu_{do} + \nu_{ds}$. -/
noncomputable def charDissimilarity {ι S S_obs Act : Type*}
    (π : ι → S_obs → PMF Act) (obs : ι → S → S_obs)
    (i : ι) (C : Finset ι) (s : S) : ℝ :=
  charOthersDissimilarity π obs i C s + charSelfDissimilarity π obs i C s

lemma charDissimilarity_def {ι S S_obs Act : Type*}
    (π : ι → S_obs → PMF Act) (obs : ι → S → S_obs)
    (i : ι) (C : Finset ι) (s : S) :
    charDissimilarity π obs i C s =
      charOthersDissimilarity π obs i C s + charSelfDissimilarity π obs i C s := by
  unfold charDissimilarity; rfl

/-- Complementarity of consensus and dissimilarity:
$\nu_c(\mathcal{C}, s) + \nu_d(\mathcal{C}, s) = 2 |\mathcal{C}|$. -/
theorem charConsensus_add_charDissimilarity {ι S S_obs Act : Type*}
    (π : ι → S_obs → PMF Act) (obs : ι → S → S_obs)
    (i : ι) (C : Finset ι) (s : S) :
    charConsensus π obs i C s + charDissimilarity π obs i C s = 2 * (C.card : ℝ) := by
  unfold charConsensus charDissimilarity charOthersConsensus charSelfConsensus
    charOthersDissimilarity charSelfDissimilarity
  simp only [jsSimilarity_def]
  have h1 : (∑ j ∈ C, (1 - jsdBase2 (π i (obs j s)) (π j (obs j s)))) +
      (∑ j ∈ C, jsdBase2 (π i (obs j s)) (π j (obs j s))) = (C.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp
  have h2 : (∑ j ∈ C, (1 - jsdBase2 (π i (obs i s)) (π j (obs i s)))) +
      (∑ j ∈ C, jsdBase2 (π i (obs i s)) (π j (obs i s))) = (C.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp
  linarith

/-- Expected advantage $\boldsymbol{\Lambda}^j(s, a) =
\mathbb{E}_{s' \sim P(\cdot \mid s, a)}[R^j(s, a, s') + \gamma V^j(s')] - V^j(s)$. -/
noncomputable def advantage {ι S Act : Type*} [Fintype S]
    (P : S → Act → PMF S) (R : ι → S → Act → S → ℝ) (γ : ℝ)
    (V : ι → S → ℝ) (j : ι) (s : S) (a : Act) : ℝ :=
  (∑ s' : S, (P s a s').toReal * (R j s a s' + γ * V j s')) - V j s

lemma advantage_def {ι S Act : Type*} [Fintype S]
    (P : S → Act → PMF S) (R : ι → S → Act → S → ℝ) (γ : ℝ)
    (V : ι → S → ℝ) (j : ι) (s : S) (a : Act) :
    advantage P R γ V j s a =
      (∑ s' : S, (P s a s').toReal * (R j s a s' + γ * V j s')) - V j s := by
  unfold advantage; rfl

/-- Sampled advantage $\hat{\boldsymbol{\Lambda}}^j(s, a, s') \coloneqq
R^j(s, a, s') + \gamma V^j(s') - V^j(s)$. -/
def sampledAdvantage {ι S Act : Type*}
    (R : ι → S → Act → S → ℝ) (γ : ℝ)
    (V : ι → S → ℝ) (j : ι) (s : S) (a : Act) (s' : S) : ℝ :=
  R j s a s' + γ * V j s' - V j s

lemma sampledAdvantage_def {ι S Act : Type*}
    (R : ι → S → Act → S → ℝ) (γ : ℝ)
    (V : ι → S → ℝ) (j : ι) (s : S) (a : Act) (s' : S) :
    sampledAdvantage R γ V j s a s' = R j s a s' + γ * V j s' - V j s := by
  unfold sampledAdvantage; rfl

/-- **Proposition 1**: Under SVMG intermediate-step dynamics
($R^j(s_{t,(k-1)}, a_t^i, s_{t,(k)}) = 0$ and undiscounted $\gamma^0 = 1$), the value-based
marginal contribution $\Delta \nu_v$ equals the sum of undiscounted sampled advantages across
all succeeding players $j \in \mathcal{C}_\sigma^i$. -/
theorem marginal_charValue_eq_sum_sampledAdvantage {n : ℕ} {S Act : Type*}
    (V : Fin n → S → ℝ) (σ : Equiv.Perm (Fin n)) (sPrev sCurr : S)
    (i : Fin n) (a : Act) :
    marginalContribution (charValue V) σ sPrev sCurr i =
      ∑ j ∈ succeedingCoalition σ i,
        sampledAdvantage (fun _ _ _ _ ↦ 0) 1 V j sPrev a sCurr := by
  simp only [marginalContribution_def, charValue_def, sampledAdvantage_def, zero_add, one_mul,
    ← Finset.sum_sub_distrib]

/-- Instrumental empowerment $\mathcal{E}^j(s, i) \coloneqq
\sup_{\pi^i \in \mathcal{P}(\mathcal{A}^i)} \mathrm{I}(A^j ; A^i \mid S = s)$ of agent $i$
on agent $j$ at state $s$, measured in bits via `InformationTheory.channelMutualInfo` over
the effective policy-influence channel
$W_{i \to j}(s) : \mathcal{A}^i \to \mathcal{P}(\mathcal{A}^j)$. -/
noncomputable def instrumentalEmpowerment {S A_i A_j : Type*} [Fintype A_i] [Fintype A_j]
    (W : S → InformationTheory.DiscreteChannel A_i A_j) (s : S) : ℝ :=
  ⨆ p : PMF A_i, InformationTheory.channelMutualInfo p (W s)

lemma instrumentalEmpowerment_def {S A_i A_j : Type*} [Fintype A_i] [Fintype A_j]
    (W : S → InformationTheory.DiscreteChannel A_i A_j) (s : S) :
    instrumentalEmpowerment W s =
      ⨆ p : PMF A_i, InformationTheory.channelMutualInfo p (W s) := by
  unfold instrumentalEmpowerment; rfl

/-- Instrumental empowerment equals the information capacity of the effective policy-influence
channel $W_{i \to j}(s)$. -/
theorem instrumentalEmpowerment_eq_infoCapacity {S A_i A_j : Type*} [Fintype A_i] [Fintype A_j]
    (W : S → InformationTheory.DiscreteChannel A_i A_j) (s : S) :
    instrumentalEmpowerment W s = InformationTheory.infoCapacity (W s) := by
  rw [instrumentalEmpowerment_def, InformationTheory.infoCapacity_def]
  rfl

/-- **Proposition 2 (Part 1, realization level)**: When each
succeeding agent $j \in \mathcal{C}_\sigma^i$ satisfies the Markov sufficiency relation
$\pi^j(\cdot \mid s_{t,(k)}) = W_{i \to j}(s_{t,(k-1)})(a_t^i)$, the entropy-based marginal
contribution $\Delta \nu_p$ equals the sum of pointwise base-2 policy entropy reductions
$H_2(\pi^j(\cdot \mid s_{t,(k-1)})) - H_2(W_{i \to j}(s_{t,(k-1)})(a_t^i))$. -/
theorem marginal_charPeak_eq_sum_pointwise_entropy_diff {n : ℕ} {S : Type*}
    {A : Fin n → Type*} [∀ j, Fintype (A j)]
    (π : PolicyProfile (Fin n) S A) (σ : Equiv.Perm (Fin n)) (sPrev sCurr : S)
    (i : Fin n) (W : ∀ j : Fin n, S → InformationTheory.DiscreteChannel (A i) (A j))
    (a : A i)
    (hMarkov : ∀ j ∈ succeedingCoalition σ i, π j sCurr = W j sPrev a) :
    marginalContribution (charPeak π) σ sPrev sCurr i =
      ∑ j ∈ succeedingCoalition σ i,
        (InformationTheory.pmfEntropyBase 2 (π j sPrev) -
          InformationTheory.pmfEntropyBase 2 (W j sPrev a)) := by
  simp only [marginalContribution_def, charPeak_def, peakedness_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hMarkov j hj]
  ring

/-- **Proposition 2 (Part 2, expectation over acting policy)**:
When the post-action state $s_{\mathrm{next}}(a)$ satisfies the Markov sufficiency relation
$\pi^j(\cdot \mid s_{\mathrm{next}}(a)) = W_{i \to j}(s_{t,(k-1)})(a)$ and
$\pi^j(\cdot \mid s_{t,(k-1)})$ is the marginal output of $W_{i \to j}(s_{t,(k-1)})$ under
$\pi^i(\cdot \mid s_{t,(k-1)})$, averaging the entropy-based marginal contribution
$\Delta \nu_p$ over $a \sim \pi^i(\cdot \mid s_{t,(k-1)})$ yields
$\sum_{j \in \mathcal{C}_\sigma^i} \mathrm{I}(A^j ; A^i \mid s_{t,(k-1)})$ (in bits). -/
theorem expected_marginal_charPeak_eq_sum_mutualInfo {n : ℕ} {S : Type*}
    {A : Fin n → Type*} [∀ j, Fintype (A j)]
    (π : PolicyProfile (Fin n) S A) (σ : Equiv.Perm (Fin n)) (sPrev : S)
    (i : Fin n) (sNext : A i → S)
    (W : ∀ j : Fin n, S → InformationTheory.DiscreteChannel (A i) (A j))
    (hMarkov : ∀ a : A i, ∀ j ∈ succeedingCoalition σ i, π j (sNext a) = W j sPrev a)
    (hmarg : ∀ j ∈ succeedingCoalition σ i,
      π j sPrev = InformationTheory.channelOutputPMF (π i sPrev) (W j sPrev)) :
    (∑ a : A i, (π i sPrev a).toReal *
      marginalContribution (charPeak π) σ sPrev (sNext a) i) =
      ∑ j ∈ succeedingCoalition σ i,
        InformationTheory.channelMutualInfo (π i sPrev) (W j sPrev) := by
  have hsum_pmf : ∑ a : A i, (π i sPrev a).toReal = 1 := by
    have htsum : (∑' a : A i, (π i sPrev a).toReal) = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun a ↦ PMF.apply_ne_top (π i sPrev) a),
        PMF.tsum_coe, ENNReal.toReal_one]
    rwa [tsum_fintype] at htsum
  calc (∑ a : A i, (π i sPrev a).toReal *
          marginalContribution (charPeak π) σ sPrev (sNext a) i)
      = ∑ a : A i, (π i sPrev a).toReal *
          ∑ j ∈ succeedingCoalition σ i,
            (InformationTheory.pmfEntropyBase 2 (π j sPrev) -
              InformationTheory.pmfEntropyBase 2 (W j sPrev a)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [marginal_charPeak_eq_sum_pointwise_entropy_diff π σ sPrev (sNext a) i W a
            (hMarkov a)]
    _ = ∑ j ∈ succeedingCoalition σ i, ∑ a : A i,
          (π i sPrev a).toReal *
            (InformationTheory.pmfEntropyBase 2 (π j sPrev) -
              InformationTheory.pmfEntropyBase 2 (W j sPrev a)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
    _ = ∑ j ∈ succeedingCoalition σ i,
          InformationTheory.channelMutualInfo (π i sPrev) (W j sPrev) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [InformationTheory.channelMutualInfo_def, hmarg j hj]
          simp_rw [InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat,
            ← InformationTheory.pmfShannonEntropyReal_def, ← sub_div, mul_div_assoc',
            ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_pmf,
            one_mul]

/-- **Proposition 2 (Part 3, instrumental empowerment attainment)**:
If in addition the acting policy $\pi^i(\cdot \mid s_{t,(k-1)})$ maximizes each conditional
mutual information $\mathrm{I}(A^j ; A^i \mid s_{t,(k-1)})$ for $j \in \mathcal{C}_\sigma^i$,
then the expected entropy-based marginal contribution induces the sum of instrumental
empowerments $\sum_{j \in \mathcal{C}_\sigma^i} \mathcal{E}^j(s_{t,(k-1)}, i)$ (in bits). -/
theorem expected_marginal_charPeak_eq_sum_instrumentalEmpowerment {n : ℕ} {S : Type*}
    {A : Fin n → Type*} [∀ j, Fintype (A j)]
    (π : PolicyProfile (Fin n) S A) (σ : Equiv.Perm (Fin n)) (sPrev : S)
    (i : Fin n) (sNext : A i → S)
    (W : ∀ j : Fin n, S → InformationTheory.DiscreteChannel (A i) (A j))
    (hMarkov : ∀ a : A i, ∀ j ∈ succeedingCoalition σ i, π j (sNext a) = W j sPrev a)
    (hmarg : ∀ j ∈ succeedingCoalition σ i,
      π j sPrev = InformationTheory.channelOutputPMF (π i sPrev) (W j sPrev))
    (hmax : ∀ j ∈ succeedingCoalition σ i, ∀ p : PMF (A i),
      InformationTheory.channelMutualInfo p (W j sPrev) ≤
        InformationTheory.channelMutualInfo (π i sPrev) (W j sPrev)) :
    (∑ a : A i, (π i sPrev a).toReal *
      marginalContribution (charPeak π) σ sPrev (sNext a) i) =
      ∑ j ∈ succeedingCoalition σ i,
        instrumentalEmpowerment (W j) sPrev := by
  have : Nonempty (PMF (A i)) := ⟨π i sPrev⟩
  rw [expected_marginal_charPeak_eq_sum_mutualInfo π σ sPrev i sNext W hMarkov hmarg]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [instrumentalEmpowerment_def]
  exact le_antisymm
    (le_ciSup (InformationTheory.bddAbove_range_channelMutualInfo (W j sPrev)) (π i sPrev))
    (ciSup_le fun p ↦ hmax j hj p)

/-- Best response predicate: action $a^{i*}$ is a best response with respect to payoff $u$ if
$u(a) \le u(a^{i*})$ for all $a \in \mathcal{A}^i$. -/
def IsBestResponse {Act : Type*} (u : Act → ℝ) (aStar : Act) : Prop :=
  ∀ a : Act, u a ≤ u aStar

lemma isBestResponse_def {Act : Type*} (u : Act → ℝ) (aStar : Act) :
    IsBestResponse u aStar = ∀ a : Act, u a ≤ u aStar := by
  unfold IsBestResponse; rfl

/-- **Proposition 3 (Part 1)**: Consensus with co-players
$j \in \mathcal{C}_\sigma^i$ increases across sub-step $k$ if and only if
$\Delta \nu_c(\mathcal{C}_\sigma^i, s_{t,(k)}) \ge 0$. -/
theorem consensus_nondecreasing_iff_marginal_nonneg {n : ℕ} {S S_obs Act : Type*}
    (π : Fin n → S_obs → PMF Act) (obs : Fin n → S → S_obs)
    (σ : Equiv.Perm (Fin n)) (sPrev sCurr : S) (i : Fin n) :
    charConsensus π obs i (succeedingCoalition σ i) sPrev ≤
      charConsensus π obs i (succeedingCoalition σ i) sCurr ↔
      0 ≤ marginalContribution (charConsensus π obs i) σ sPrev sCurr i := by
  rw [marginalContribution_def, sub_nonneg]

/-- **Proposition 3 (Part 2)**: Any action $a_t^i \in \mathcal{A}^i$
maximizing the consensus marginal contribution $a \mapsto \Delta \nu_c(\mathcal{C}_\sigma^i,
s_{\mathrm{next}}(a))$ is a best response with respect to the consensus payoff
$a \mapsto \nu_c(\mathcal{C}_\sigma^i, s_{\mathrm{next}}(a))$. -/
theorem isBestResponse_charConsensus_of_maximizes_marginal {n : ℕ} {S S_obs Act : Type*}
    (π : Fin n → S_obs → PMF Act) (obs : Fin n → S → S_obs)
    (σ : Equiv.Perm (Fin n)) (sPrev : S) (sNext : Act → S) (i : Fin n) (aStar : Act)
    (hmax : ∀ a : Act,
      marginalContribution (charConsensus π obs i) σ sPrev (sNext a) i ≤
        marginalContribution (charConsensus π obs i) σ sPrev (sNext aStar) i) :
    IsBestResponse (fun a ↦ charConsensus π obs i (succeedingCoalition σ i) (sNext a)) aStar := by
  intro a
  have h := hmax a
  simp only [marginalContribution_def] at h
  linarith

/-! ### Non-Vacuity Domain Witness and Errata Counterexamples -/

/-- Player 2's pre-key action distribution `(0.1, 0.55, 0.3, 0.05)` over `{up, down, left, right}`
from Figure 1 of `arXiv:2508.15652v2`. -/
noncomputable def lockKeyPolicyBefore : PMF (Fin 4) :=
  PMF.ofFintype (fun j : Fin 4 ↦ ENNReal.ofReal (![(1 / 10 : ℝ), 11 / 20, 3 / 10, 1 / 20] j)) (by
    rw [← ENNReal.toReal_eq_one_iff]
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num)

/-- Player 2's post-key action distribution `(0.05, 0.1, 0.8, 0.05)` over `{up, down, left, right}`
from Figure 1 after Player 1 opens the green lock. -/
noncomputable def lockKeyPolicyAfter : PMF (Fin 4) :=
  PMF.ofFintype (fun j : Fin 4 ↦ ENNReal.ofReal (![(1 / 20 : ℝ), 1 / 10, 4 / 5, 1 / 20] j)) (by
    rw [← ENNReal.toReal_eq_one_iff]
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num)

/-- Concrete verification of Figure 1: when Player 1 steps on
the key and opens the green lock, Player 2's decision certainty (peakedness $\mathcal{H}$)
strictly increases, yielding a strictly positive peak-based marginal contribution
$\Delta \nu_p > 0$. -/
theorem lockKey_peakedness_strictly_increases :
    peakedness lockKeyPolicyBefore < peakedness lockKeyPolicyAfter := by
  have hconv := Real.strictConvexOn_mul_log
  have hne : (4 / 5 : ℝ) ≠ 1 / 20 := by norm_num
  have hmem1 : (4 / 5 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
  have hmem2 : (1 / 20 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
  have ha1 : (0 : ℝ) < 2 / 3 := by norm_num
  have hb1 : (0 : ℝ) < 1 / 3 := by norm_num
  have hab1 : (2 / 3 : ℝ) + 1 / 3 = 1 := by norm_num
  have h1 := hconv.2 hmem1 hmem2 hne ha1 hb1 hab1
  have h2 := hconv.2 hmem1 hmem2 hne hb1 ha1 (by norm_num : (1 / 3 : ℝ) + 2 / 3 = 1)
  simp only [smul_eq_mul] at h1 h2
  have heq1 : (2 / 3 : ℝ) * (4 / 5) + (1 / 3) * (1 / 20) = 11 / 20 := by norm_num
  have heq2 : (1 / 3 : ℝ) * (4 / 5) + (2 / 3) * (1 / 20) = 3 / 10 := by norm_num
  rw [heq1] at h1
  rw [heq2] at h2
  have hsum_ineq :
      (11 / 20 : ℝ) * Real.log (11 / 20) + (3 / 10 : ℝ) * Real.log (3 / 10) <
        (4 / 5 : ℝ) * Real.log (4 / 5) + (1 / 20 : ℝ) * Real.log (1 / 20) := by
    linarith
  have hbefore : InformationTheory.pmfShannonEntropyReal lockKeyPolicyBefore =
      -((1 / 10 : ℝ) * Real.log (1 / 10) + (11 / 20 : ℝ) * Real.log (11 / 20) +
        (3 / 10 : ℝ) * Real.log (3 / 10) + (1 / 20 : ℝ) * Real.log (1 / 20)) := by
    simp only [InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_four,
      lockKeyPolicyBefore, PMF.ofFintype_apply, Real.negMulLog, Matrix.cons_val]
    norm_num
    ring
  have hafter : InformationTheory.pmfShannonEntropyReal lockKeyPolicyAfter =
      -((1 / 20 : ℝ) * Real.log (1 / 20) + (1 / 10 : ℝ) * Real.log (1 / 10) +
        (4 / 5 : ℝ) * Real.log (4 / 5) + (1 / 20 : ℝ) * Real.log (1 / 20)) := by
    simp only [InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_four,
      lockKeyPolicyAfter, PMF.ofFintype_apply, Real.negMulLog, Matrix.cons_val]
    norm_num
    ring
  simp only [peakedness_def, InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat,
    ← InformationTheory.pmfShannonEntropyReal_def]
  have hlt_nats :
      InformationTheory.pmfShannonEntropyReal lockKeyPolicyAfter <
        InformationTheory.pmfShannonEntropyReal lockKeyPolicyBefore := by
    linarith
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith [div_lt_div_of_pos_right hlt_nats hlog_pos]

/-- Non-vacuity witness for Proposition 2: for $n = 2$ players with Boolean actions and state
space `Option Bool`, taking $\sigma = \mathrm{id}$, acting agent $i = 0$ with uniform policy
$\pi^0(\cdot \mid \mathrm{none})$, noiseless channel $W_{0 \to 1}(\mathrm{none})(a) = \delta_a$,
and $\pi^1(\cdot \mid \mathrm{none}) = \mathrm{Unif}(\mathrm{Bool})$, $\pi^1(\cdot \mid
\mathrm{some}\ a) = \delta_a$ satisfies `hMarkov`, `hmarg`, and `hmax` simultaneously, with
expected marginal peakedness equal to $1$ bit. -/
theorem prop2_empowerment_nonvacuous :
    let π : PolicyProfile (Fin 2) (Option Bool) (fun _ ↦ Bool) :=
      fun j s ↦
        if j = 0 then PMF.uniformFintype Bool
        else match s with
          | none => PMF.uniformFintype Bool
          | some a => PMF.pure a
    let σ : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
    let sPrev : Option Bool := none
    let sNext : Bool → Option Bool := some
    let W : ∀ _j : Fin 2, Option Bool → InformationTheory.DiscreteChannel Bool Bool :=
      fun _ _ a ↦ PMF.pure a
    (∀ a : Bool, ∀ j ∈ succeedingCoalition σ 0, π j (sNext a) = W j sPrev a) ∧
    (∀ j ∈ succeedingCoalition σ 0,
      π j sPrev = InformationTheory.channelOutputPMF (π 0 sPrev) (W j sPrev)) ∧
    (∀ j ∈ succeedingCoalition σ 0, ∀ p : PMF Bool,
      InformationTheory.channelMutualInfo p (W j sPrev) ≤
        InformationTheory.channelMutualInfo (π 0 sPrev) (W j sPrev)) ∧
    (∑ a : Bool, (π 0 sPrev a).toReal *
      marginalContribution (charPeak π) σ sPrev (sNext a) 0) = 1 := by
  intro π σ sPrev sNext W
  have hsuc : succeedingCoalition σ 0 = {1} := by
    ext j
    fin_cases j <;> simp [mem_succeedingCoalition_iff, σ]
  have hMarkov : ∀ a : Bool, ∀ j ∈ succeedingCoalition σ 0, π j (sNext a) = W j sPrev a := by
    intro a j hj
    rw [hsuc, Finset.mem_singleton] at hj
    subst hj
    rfl
  have hmarg : ∀ j ∈ succeedingCoalition σ 0,
      π j sPrev = InformationTheory.channelOutputPMF (π 0 sPrev) (W j sPrev) := by
    intro j hj
    rw [hsuc, Finset.mem_singleton] at hj
    subst hj
    ext b
    simp [π, sPrev, W, InformationTheory.channelOutputPMF_apply_fintype,
      PMF.uniformFintype_apply, PMF.pure_apply]
  have hmax : ∀ j ∈ succeedingCoalition σ 0, ∀ p : PMF Bool,
      InformationTheory.channelMutualInfo p (W j sPrev) ≤
        InformationTheory.channelMutualInfo (π 0 sPrev) (W j sPrev) := by
    intro j hj p
    rw [hsuc, Finset.mem_singleton] at hj
    subst hj
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hout : ∀ q : PMF Bool,
        InformationTheory.channelOutputPMF q (W 1 sPrev) = q := by
      intro q
      ext b
      simp [W, InformationTheory.channelOutputPMF_def]
    rw [InformationTheory.channelMutualInfo_def, InformationTheory.channelMutualInfo_def,
      hout p, hout (π 0 sPrev)]
    have hzero : ∀ q : PMF Bool,
        (∑ a : Bool, (q a).toReal *
          InformationTheory.pmfShannonEntropyReal (W 1 sPrev a)) = 0 := by
      intro q
      simp [W, InformationTheory.pmfShannonEntropyReal_pure]
    rw [hzero p, hzero (π 0 sPrev), sub_zero, sub_zero]
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    have hcard : InformationTheory.pmfShannonEntropyReal p ≤ Real.log (Fintype.card Bool) :=
      InformationTheory.pmfShannonEntropyReal_le_log_card p
    have hunif :
        InformationTheory.pmfShannonEntropyReal (π 0 sPrev) = Real.log (Fintype.card Bool) :=
      (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff
        (PMF.uniformFintype Bool)).mpr rfl
    linarith
  refine ⟨hMarkov, hmarg, hmax, ?_⟩
  rw [expected_marginal_charPeak_eq_sum_mutualInfo π σ sPrev 0 sNext W hMarkov hmarg, hsuc,
    Finset.sum_singleton, InformationTheory.channelMutualInfo_def]
  have hout : InformationTheory.channelOutputPMF (π 0 sPrev) (W 1 sPrev) = π 0 sPrev := by
    ext b
    simp [W, InformationTheory.channelOutputPMF_def]
  have hzero :
      (∑ a : Bool, (π 0 sPrev a).toReal *
        InformationTheory.pmfShannonEntropyReal (W 1 sPrev a)) = 0 := by
    simp [W, InformationTheory.pmfShannonEntropyReal_pure]
  have hunif :
      InformationTheory.pmfShannonEntropyReal (π 0 sPrev) = Real.log 2 := by
    change InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log 2
    simpa [Fintype.card_bool] using
      (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff
        (PMF.uniformFintype Bool)).mpr rfl
  rw [hout, hzero, sub_zero, hunif,
    div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]

/-- Discrepancy 1 counterexample (`main.tex` Eq. (3), `main.tex:389`): for $n = 2$ players
with Boolean local states and deterministic transition flipping both bits, truncating the
sub-step product at $n - 1 = 1$ leaves the second player's transition unconstrained and yields
probability $1 \neq 0$ for an impossible target state $(true, false)$ from $(false, false)$. -/
theorem errata_mg_decomposition_truncated_product_ne :
    let step : ∀ _i : Fin 2, (Fin 2 → Bool) → Unit → PMF (Fin 2 → Bool) :=
      fun i s _ ↦ PMF.pure (Function.update s i (!s i))
    let s₀ : Fin 2 → Bool := fun _ ↦ false
    let s₁ : Fin 2 → Bool := fun j ↦ decide (j = 0)
    (∏ k : Fin 1,
      step (Equiv.refl (Fin 2) ⟨k.val, by omega⟩)
        (intermediateState (Equiv.refl (Fin 2)) s₀ s₁ ⟨k.val, by omega⟩) ()
        (intermediateState (Equiv.refl (Fin 2)) s₀ s₁ ⟨k.val + 1, by omega⟩)) ≠
    (∏ k : Fin 2,
      step (Equiv.refl (Fin 2) k)
        (intermediateState (Equiv.refl (Fin 2)) s₀ s₁ k.castSucc) ()
        (intermediateState (Equiv.refl (Fin 2)) s₀ s₁ k.succ)) := by
  intro step s₀ s₁
  simp only [Fin.prod_univ_one, Fin.prod_univ_two, Fin.val_zero, Equiv.refl_apply,
    step, PMF.pure_apply]
  intro h
  have hfalse : intermediateState (Equiv.refl (Fin 2)) s₀ s₁ (Fin.succ 1) ≠
      Function.update (intermediateState (Equiv.refl (Fin 2)) s₀ s₁ (Fin.castSucc 1)) 1
        (!(intermediateState (Equiv.refl (Fin 2)) s₀ s₁ (Fin.castSucc 1) 1)) := by
    intro heq
    have h1 := congrFun heq 1
    simp [intermediateState_def, s₀, s₁] at h1
  have htrue : intermediateState (Equiv.refl (Fin 2)) s₀ s₁ ⟨0 + 1, by omega⟩ =
      Function.update (intermediateState (Equiv.refl (Fin 2)) s₀ s₁ ⟨0, by omega⟩) ⟨0, by omega⟩
        (!(intermediateState (Equiv.refl (Fin 2)) s₀ s₁ ⟨0, by omega⟩ ⟨0, by omega⟩)) := by
    ext j
    fin_cases j <;> simp [intermediateState_def, s₀, s₁]
  simp only [htrue, hfalse, ↓reduceIte, mul_zero] at h
  exact one_ne_zero h

/-- Discrepancy 2 counterexample (`main.tex` Proposition 2, `main.tex:579-584, 1554-1564`): when
agent $0$ chooses uniformly between $a_0 = false$ (leaving agent $1$ uniform on `Bool`, entropy
$1$ bit) and $a_0 = true$ (making agent $1$ deterministic on `Bool`, entropy $0$ bits), the
fixed-action entropy difference for $a_0 = false$ is $H_2(A^1) - H_2(A^1 \mid A^0 = false) < 0$,
whereas the conditional mutual information $\mathrm{I}(A^1; A^0) > 0$. -/
theorem errata_pointwise_entropy_diff_ne_mutual_info :
    let p0 : PMF Bool := PMF.uniformFintype Bool
    let W : InformationTheory.DiscreteChannel Bool Bool :=
      fun a ↦ bif a then PMF.pure true else PMF.uniformFintype Bool
    let p1 : PMF Bool := InformationTheory.channelOutputPMF p0 W
    InformationTheory.pmfEntropyBase 2 p1 - InformationTheory.pmfEntropyBase 2 (W false) ≠
      InformationTheory.channelMutualInfo p0 W := by
  intro p0 W p1
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ne : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hWfalse : InformationTheory.pmfShannonEntropyReal (W false) = Real.log 2 := by
    simp only [W, Bool.cond_false]
    exact (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff
      (PMF.uniformFintype Bool)).mpr rfl
  have hWtrue : InformationTheory.pmfShannonEntropyReal (W true) = 0 := by
    simp [W, InformationTheory.pmfShannonEntropyReal_pure]
  have hp1_le : InformationTheory.pmfShannonEntropyReal p1 ≤ Real.log 2 := by
    simpa [Fintype.card_bool] using InformationTheory.pmfShannonEntropyReal_le_log_card p1
  have hmi : InformationTheory.channelMutualInfo p0 W =
      InformationTheory.pmfEntropyBase 2 p1 - (1 / 2 : ℝ) := by
    rw [InformationTheory.channelMutualInfo_def, InformationTheory.pmfEntropyBase_def,
      Nat.cast_ofNat, ← InformationTheory.pmfShannonEntropyReal_def]
    simp only [p1, p0, Fintype.sum_bool, PMF.uniformFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, hWfalse, hWtrue]
    field_simp [hlog_ne]
    ring
  have hWfalse_b2 : InformationTheory.pmfEntropyBase 2 (W false) = 1 := by
    rw [InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat,
      ← InformationTheory.pmfShannonEntropyReal_def, hWfalse, div_self hlog_ne]
  rw [hWfalse_b2, hmi]
  linarith

end Papers.arxiv_2508_15652
