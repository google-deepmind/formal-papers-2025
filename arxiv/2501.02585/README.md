# Indefinite Descriptive Proximities Inherent in Dynamical Systems. An Axiomatic Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2501.02585v1` (*Indefinite Descriptive Proximities Inherent in Dynamical Systems. An Axiomatic Approach*, by James Francis Peters, Tane Vergili, Fatih Ucan, and Divagar Vakeesan), verified under standard Lean axioms in `namespace Papers.arxiv_2501_02585`.

## Formalization Notes

Where formulas, proof steps, or numerical example thresholds in `arxivdynamic.tex` require edge-case qualification (such as non-injective probes on $\mathcal{K}_\Phi$, active-waveform hypotheses for clock-tick energy variation, and decimal threshold typos in Examples 4 and 5), each item is documented in `## Formalization Notes` alongside both a machine-checked counterexample to the unqualified literal reading and the corresponding sharply formulated theorem.

### Statement & Formalization Notes for `arXiv:2501.02585v1`

This document records formalization notes and statement/threshold refinements identified while translating *Indefinite Descriptive Proximities Inherent in Dynamical Systems. An Axiomatic Approach* (`arXiv:2501.02585v1`, `arxivdynamic.tex`) by James Francis Peters, Tane Vergili, Fatih Ucan, and Divagar Vakeesan into Lean 4. For each item below, the formalization provides both a machine-checked counterexample to the literal unqualified expression under standard Lean axioms and a sharply formulated version preserving the intended mathematical result.

---

### 1. Pairwise Subtraction Expression in Axiom 2 (`arxivdynamic.tex:293-300`)

- **Printed text (`line 296`)**: $d^\Phi(A, B) = r \in \mathbb{R}^{\ge 0},\; \text{i.e.},\; |\Phi(A)| - |\Phi(B)| = r$.
- **Mathematical note**: While $d^\Phi(A, B) \in \mathbb{R}_{\ge 0}$ holds unconditionally for all subsets $A, B \subseteq X$, the signed difference $|\Phi(A)| - |\Phi(B)|$ is antisymmetric in $(A, B)$ and neither nonnegative nor equal to $d^\Phi(A, B) = \inf_{a \in A, b \in B} \|\Phi(a) - \Phi(b)\|$ under either finite-set cardinality (`Set.ncard`) or Euclidean feature norm:
  - Under cardinality, single-value panels $A$ and $E$ on $\mathbb{T}^2$ satisfy $|\Phi(A)| = |\Phi(E)| = 1$ so $|\Phi(A)| - |\Phi(E)| = 0 \neq 316 = d^\Phi(A, E)$, and $|\Phi(A)| - |\Phi(A \cup E)| = -1 < 0$ (`Papers.arxiv_2501_02585.not_descriptiveDist_eq_ncard_sub`).
  - Under Euclidean norm on singletons, $\Phi(x) = (x)$ at $a = 1, b = 2$ gives $\|\Phi(1)\| - \|\Phi(2)\| = -1 < 0 \neq 1 = d^\Phi(\{1\}, \{2\})$ (`Papers.arxiv_2501_02585.not_descriptiveDist_singleton_eq_norm_sub`).
- **Sharp formulation**: Nonnegativity $d^\Phi(A, B) \ge 0$ (`Papers.arxiv_2501_02585.exists_nonneg_descriptiveDist`), the singleton identity $d^\Phi(\{a\}, \{b\}) = \|\Phi(a) - \Phi(b)\|$ (`Papers.arxiv_2501_02585.descriptiveDist_singleton`), and the reverse-triangle lower bound $\bigl|\|\Phi(a)\| - \|\Phi(b)\|\bigr| \le d^\Phi(\{a\}, \{b\})$ (`Papers.arxiv_2501_02585.abs_norm_sub_le_descriptiveDist_singleton`).

---

### 2. Infimum Distance $d^\Phi$ vs. Hausdorff Distance $d_H^\Phi$ in Remark 2 (`arxivdynamic.tex:332-339`, `596`)

- **Printed text (`line 335`)**: *"We assume that $d^\Phi(A, B) = d_H(\Phi(A), \Phi(B)) = r \in \mathbb{R}^{0+}$."*
- **Mathematical note**: Equality $d^\Phi(A, B) = d_H(\Phi(A), \Phi(B))$ holds whenever $\Phi(A) = \{u\}$ and $\Phi(B) = \{v\}$ are singletons, such as constant-wavelength panels or singleton states (`Papers.arxiv_2501_02585.descriptiveDist_eq_descriptiveHausdorffDist_of_singleton_desc`). For multi-point compact descriptions, $d^\Phi(A, B)$ measures closest approach whereas $d_H(\Phi(A), \Phi(B))$ measures mutual worst-case Hausdorff deviation: for $A = \{0\}$ and $B = \{0, 1\}$ in $\mathbb{R}$ with $\Phi(x) = (x)$, $d^\Phi(A, B) = 0$ while $d_H(\Phi(A), \Phi(B)) = 1$ (`Papers.arxiv_2501_02585.exists_compact_descriptiveDist_ne_descriptiveHausdorffDist`).
- **Sharp formulation**: General comparison inequality $d^\Phi(A, B) \le d_H^\Phi(A, B)$ on all nonempty subsets with compact descriptions (`Papers.arxiv_2501_02585.descriptiveDist_le_descriptiveHausdorffDist`), exact equality on singleton-description sets (`Papers.arxiv_2501_02585.descriptiveDist_eq_descriptiveHausdorffDist_of_singleton_desc`), and direct formulation of hyperspace descriptive sensitivity (`arxivdynamic.tex:596`) via $d_H^\Phi$ (`Papers.arxiv_2501_02585.IsHyperspaceDescriptivelySensitive`).

---

### 3. Pseudometric vs. Metric Structure on $\mathcal{K}_\Phi$ (`arxivdynamic.tex:343-345`)

- **Printed text (`lines 344-345`)**: $\mathcal{K}_\Phi = \{A \in 2^X : \Phi(A) \text{ is compact}\}$. *"Then $d_H^\Phi$ defines a metric on $\mathcal{K}_\Phi$."*
- **Mathematical note**: Two edge cases distinguish pseudometrics from metrics on $\mathcal{K}_\Phi$:
  1. When $\Phi$ is not injective (as in Example 1's torus wavelength probe), distinct nonempty subsets $A \neq B$ can have identical compact descriptions $\Phi(A) = \Phi(B)$, giving $d_H^\Phi(A, B) = 0$ with $A \neq B$ (`Papers.arxiv_2501_02585.exists_ne_descriptiveHausdorffDist_eq_zero`).
  2. Since $\Phi(\emptyset) = \emptyset$ is compact, $\emptyset \in \mathcal{K}_\Phi$; mathematically $d_H(Q, \emptyset) = +\infty$ for nonempty $Q$, while totalizing $d_H(Q, \emptyset) := 0$ in $\mathbb{R}$ breaks the triangle inequality across $\emptyset$ (`Papers.arxiv_2501_02585.exists_empty_violates_descriptiveHausdorffDist_triangle`).
- **Sharp formulation**:
  - `Papers.arxiv_2501_02585.instPseudoEMetricSpaceCompactDescribedSet` equips all of $\mathcal{K}_\Phi$ with the canonical $[0, \infty]$-valued Hausdorff extended pseudometric.
  - `Papers.arxiv_2501_02585.instPseudoMetricSpaceNonemptyCompactDescribedSet` equips $\mathcal{K}_\Phi^+ = \{A \subseteq X : A \neq \emptyset \wedge \Phi(A) \text{ is compact}\}$ with the real-valued descriptive Hausdorff pseudometric, which is point-separating when $\Phi$ is injective (`Papers.arxiv_2501_02585.NonemptyCompactDescribedSet.dist_eq_zero_iff_of_injective`).
  - `Papers.arxiv_2501_02585.instMetricSpaceCompactCompleteDescriptions` equips the collection of nonempty compact complete descriptions $\{\Phi(A) : A \in \mathcal{K}_\Phi^+\}$ with a genuine `MetricSpace` (hence Hausdorff `T2Space`), and Corollary 1 (`Papers.arxiv_2501_02585.descriptiveHausdorffTopology_fundamental`) establishes the induced topology $\tau_H^\Phi$ across all three carriers.

---

### 4. Static vs. Multi-Stage Limit Distance in Definition 6 and Lemma 1 (`arxivdynamic.tex:380-387, 454-461`)

- **Printed text**: Definition 6 (`\label{def:dlim}`, `line 385`) writes $d^{\lim\Phi}(A, B) = \lim_{|\Phi(A)-\Phi(B)| \to 0} d^\Phi(A, B) = 0$, and the proof of Lemma 1 (`\label{lemma:indefiniteDescriptively}`, `line 460`) writes $d^\Phi(A, B) = d^{\lim\Phi}(A, B)$.
- **Mathematical note**: Along any sequence of pairs $(A_k, B_k)$ of nonempty compactly-described sets with $d_H^\Phi(A_k, B_k) \to 0$, $d^\Phi(A_k, B_k) \to 0$ holds unconditionally (`Papers.arxiv_2501_02585.tendsto_descriptiveDist_zero_of_descriptiveHausdorffDist_zero`), whereas for fixed descriptively far sets $A, B$ one has $d^\Phi(A, B) > 0 \neq 0$ (`Papers.arxiv_2501_02585.exists_descriptiveDist_ne_zero_squeeze_limit`).
- **Sharp formulation**: Representing evolving physical descriptions by multi-stage probe sequences `IndefiniteProbeFamily` ($\boldsymbol{\Phi} = (\Phi_k)_{k \in \mathbb{N}}$) with asymptotic distance $d^{\lim\boldsymbol{\Phi}}(A, B) = \lim_{k \to \infty} d^{\Phi_k}(A, B)$ (`Papers.arxiv_2501_02585.indefiniteDescriptiveDist`) yields exact agreement $d^{\lim\Phi}(A, B) = d^\Phi(A, B)$ for lifted static probes (`Papers.arxiv_2501_02585.descriptiveProximitySpace_isIndefinite`) and uniformly convergent probe sequences (`Papers.arxiv_2501_02585.tendsto_descriptiveDist_of_tendstoUniformlyOn`), proving Lemma 1, Theorem 1 (`Papers.arxiv_2501_02585.dynamicalSystem_descriptiveProximity_isIndefinite`), and Theorem 2 (`Papers.arxiv_2501_02585.chaoticDynamicalSystem_descriptiveProximity_isIndefinite`), while strictly generalizing stagewise proximity on the Saturn-ring model (`Papers.arxiv_2501_02585.saturnRingPanels_indefinitelyNear_not_stagewise`).

---

### 5. Intermediate Proof Step in Lemma 2 (`arxivdynamic.tex:476-483`)

- **Printed text (`line 482`)**: *"From Axiom 2, all descriptive Hausdorff distances $d_H(\Phi(A), \Phi(B))$ approach zero"*.
- **Mathematical note**: On any dynamical system whose probe maps separate at least two points (such as `{0}` and `{1}` in `bikerWaveformCDS`), $d_H(\Phi_k(\{0\}), \Phi_k(\{1\})) \ge 1$ does not approach zero (`Papers.arxiv_2501_02585.not_forall_descriptiveHausdorffDist_eq_zero`).
- **Sharp formulation**: The conclusions of Lemma 2 and Theorem 3 do not require $d_H(\Phi(A), \Phi(B)) \to 0$: equipping `IndefiniteCompactDescribedSet P` with the supremum extended Hausdorff pseudometric $\sup_{k \in \mathbb{N}} \mathrm{hausdorffEDist}(\Phi_k(A), \Phi_k(B))$ (`Papers.arxiv_2501_02585.instPseudoEMetricSpaceIndefiniteCompactDescribedSet`) induces a genuine, non-indiscrete indefinite descriptive Hausdorff topology $\tau_H^{\lim\boldsymbol{\Phi}}$ on every physical and dynamical system (`Papers.arxiv_2501_02585.indefiniteDescriptiveHausdorffTopology_physical`, `Papers.arxiv_2501_02585.dynamicalSystem_has_indefiniteDescriptiveHausdorffTopology`, `Papers.arxiv_2501_02585.bikerWaveformCDS_indefiniteTopology_nontrivial`).

---

### 6. Active-Waveform Condition in Theorem 4 (`arxivdynamic.tex:720-722`)

- **Printed text (`lines 721-722`)**: *"Let $X$ be a dynamical system with waveform $m(t)$ at time $t$. The energy of $X$ varies with every clock tick."*
- **Mathematical note**: If a continuous nontrivial waveform vanishes across a quiescent interval $[t_1, t_2]$ (for example $m(t) = \max(0, t - 1)$ on $[0, 1]$), cumulative waveform energy $E_m(t_0, t) = \int_{t_0}^t |m(s)|^2\,ds$ remains unchanged between $t_1$ and $t_2$ (`Papers.arxiv_2501_02585.exists_nontrivial_waveform_energy_const_ticks`).
- **Sharp formulation**: When $m : \mathbb{R} \to \mathbb{R}$ is continuous and non-identically-zero on every nonempty open interval, $t \mapsto E_m(t_0, t)$ is strictly increasing (`Papers.arxiv_2501_02585.waveformEnergy_strictMono_of_active`) and takes distinct values at all distinct clock ticks $t_1 \neq t_2$ (`Papers.arxiv_2501_02585.waveformEnergy_ne_of_clockTick_ne`), instantiated unconditionally on the harmonic waveform $m(t) = \sin t$ (`Papers.arxiv_2501_02585.waveformEnergy_sin_ne_of_ne`).

---

### 7. Numerical Threshold Typos in Examples 4 and 5 (`arxivdynamic.tex:823-831, 893-915`)

- **Example 4 (`\label{ex:fr19}`, `lines 824-829`)**:
  - **Printed text**: Sets $\epsilon = 0.03$ and states $L6^{+ve} \mathrel{\delta_{\Phi_o}} L6^{-ve}$ ($3^\circ$) and $L8^{+ve} \mathrel{\delta_{\Phi_o}} L8^{-ve}$ ($4^\circ$) from Table 2.
  - **Mathematical note**: In Table 2, $E_{\mathrm{diss}}(L6) = |33.1404 - 33.3126| = 0.1722$ and $E_{\mathrm{diss}}(L8) = |33.6902 - 33.9613| = 0.2711$, neither of which is $< 0.03$ (`Papers.arxiv_2501_02585.example_frame19_literal_eps_counterexample`). The printed $\epsilon = 0.03$ is a decimal typo for $\epsilon = 0.3 \in [0, 1]$, at which all four assertions $1^\circ$–$4^\circ$ hold simultaneously (`Papers.arxiv_2501_02585.example_frame19_repaired_eps`).
- **Example 5 (`\label{ex:fr2426}`, `lines 894-912`)**:
  - **Printed text**: Sets $\epsilon = 0.2$ and in item $1^\circ$ (`line 903`) writes $|34.5799 - 34.3714| = 0.2085 < \epsilon$ (with minor subscript typos $+L_4$/$-veL_4$ for $-L_4$/$-veL_6$ in `lines 905, 909`).
  - **Mathematical note**: Since $0.2085 > 0.2$, item $1^\circ$ fails at the strict threshold $\epsilon = 0.2$, whereas items $2^\circ$ ($0.0638 < 0.2$), $3^\circ$ ($0.0553 < 0.2$), and $4^\circ$ ($0.0749 < 0.2$) hold (`Papers.arxiv_2501_02585.example_frames24_26_literal_eps_counterexample`). At $\epsilon = 0.21 \in [0, 1]$ (or any $\epsilon \in (0.2085, 1]$), all four inter-frame lobe pairs $+L_4, -L_4, +L_6, -L_6$ satisfy relaxed proximity simultaneously (`Papers.arxiv_2501_02585.example_frames24_26_repaired_eps`).

## Source & Attribution

- **Title**: *Indefinite Descriptive Proximities Inherent in Dynamical Systems. An Axiomatic Approach*
- **Author(s)**: James Francis Peters, Tane Vergili, Fatih Ucan, Divagar Vakeesan
- **Copyright**: Copyright © 2025 James Francis Peters, Tane Vergili, Fatih Ucan, Divagar Vakeesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.02585 (`arXiv:2501.02585v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (formalization adaptations licensed under Apache-2.0). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Mathematical Scope

Every definition, axiom analysis, lemma, corollary, theorem, remark, and numerical example in `arxivdynamic.tex` (`arXiv:2501.02585v1`) is formalized across four domain submodules re-exported by `Papers/arxiv_2501_02585.lean`:

1. **`Papers/arxiv_2501_02585/DescriptiveProximity.lean`** (Section 2, *Preliminaries*, `arxivdynamic.tex:229-397`):
   - Probe maps $\Phi : X \to \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), complete descriptions `completeDescription`, descriptive distance `descriptiveDist`, and the Čech descriptive proximity relation `DescriptivelyProximal` (including symmetry, nonemptiness, reflexivity, and distribution over binary unions `descriptivelyProximal_union_right_iff`).
   - Concrete two-dimensional torus surface model `TorusSurface := UnitAddCircle × UnitAddCircle` with five pairwise disjoint nonempty rectangular panels $A, B, C, E, H$ and $304\,\mathrm{nm}$ wavelength probe proving all eight assertions of Example 1 (`torusPanels_descriptiveProximity`).
   - Analysis of Axioms 1 and 2 (`completeDescription_ncard_pos_of_finite`, `exists_nonneg_descriptiveDist`, `abs_norm_sub_le_descriptiveDist_singleton`, and counterexamples `not_descriptiveDist_eq_ncard_sub`, `not_descriptiveDist_singleton_eq_norm_sub`).
   - Minimax formula `hausdorffDist_nonemptyCompacts_eq_max_sSup` on nonempty compact subsets of $\mathbb{R}^m$, descriptive Hausdorff distances `descriptiveHausdorffDist` and `descriptiveHausdorffEDist`, comparison inequality `descriptiveDist_le_descriptiveHausdorffDist`, pseudometric/metric structures on `CompactDescribedSet`, `NonemptyCompactDescribedSet`, and `CompactCompleteDescriptions`, and Corollary 1 (`descriptiveHausdorffTopology_fundamental`).
   - Asymptotic squeeze convergence `tendsto_descriptiveDist_zero_of_descriptiveHausdorffDist_zero`, multi-stage probe families `IndefiniteProbeFamily`, `indefiniteDescriptiveDist`, `IndefinitelyDescriptivelyNear`, and the Saturn-ring particle-panel separation witness (`saturnRingPanels_indefinitelyNear_not_stagewise`, Example 2).

2. **`Papers/arxiv_2501_02585/IndefiniteChaos.lean`** (Section 3, *Chaotic dynamical system*, `arxivdynamic.tex:417-490`):
   - `RelationalSystem`, `PhysicalDynamicalSystem`, Schief's metric separation property `SatisfiesSchiefSeparation`, and `ChaoticDynamicalSystem`.
   - Concrete infinite-piece self-similar waveform system `bikerWaveformCDS` on $[0, 1] \subseteq \mathbb{R}$ (`bikerWaveformCDS_infinite_pieces`, Example 3).
   - Uniform-convergence transfer `tendsto_descriptiveDist_of_tendstoUniformlyOn` and indefiniteness theorems for descriptive proximity spaces on physical collections (`descriptiveProximitySpace_isIndefinite`, Lemma 1), dynamical systems (`dynamicalSystem_descriptiveProximity_isIndefinite`, Theorem 1), and chaotic dynamical systems (`chaoticDynamicalSystem_descriptiveProximity_isIndefinite`, Theorem 2).
   - Supremum extended Hausdorff pseudometric and induced indefinite descriptive Hausdorff topology on `IndefiniteCompactDescribedSet`, proving Lemma 2 (`indefiniteDescriptiveHausdorffTopology_physical`), Theorem 3 (`dynamicalSystem_has_indefiniteDescriptiveHausdorffTopology`), and non-indiscrete separation (`bikerWaveformCDS_indefiniteTopology_nontrivial`).

3. **`Papers/arxiv_2501_02585/DescriptiveDynamics.lean`** (Section 4, *Descriptive Case*, `arxivdynamic.tex:492-618`):
   - Forward and descriptive orbits (`orbitPos`, `orbitNat`), `DescriptiveDynamicalSystem`, descriptive fixed and period-$m$ sets and points (`IsDescriptiveFixedSet`, `IsDescriptivePeriodSet`, `IsDescriptiveFixedPt`, `IsDescriptivePeriodPt`), and `descriptivePeriodicPts`.
   - Minimal descriptive period bound `exists_le_isDescriptivePeriodSet_of_periodSet` and sinusoidal non-converseness witness `exists_descriptiveFixedSet_not_periodicSet` (Remark 4).
   - Compact hyperspace map `hyperspaceMap` ($\bar{f}$ on `TopologicalSpace.NonemptyCompacts X`), `hyperspaceExtension` ($e(A)$), and the five-part Román-Flores lemma (`hyperspaceExtension_properties`, Lemma 3).
   - Hyperspace descriptive Devaney chaos (`IsHyperspaceDescriptivelyChaotic`), periodic-density transfer (`dense_hyperspaceDescriptivePeriodicSets_of_dense_periodicSets`, Lemma 4), positive-time topological transitivity transfer (`isHyperspaceDescriptivelyTransitive_of_posTopologicallyTransitive`, Lemma 5), and an unconditional infinite-metric-space joint witness via the symmetric tent map on $[0, 1]$ (`tentMapIcc_hyperspace_descriptivelyChaotic`).

4. **`Papers/arxiv_2501_02585/RelaxedEnergy.lean`** (Section 5, *Application: Relaxed Descriptive Proximities*, `arxivdynamic.tex:659-915`):
   - Scalar and point-level relaxed descriptive proximity (`RelaxedDescriptiveProximity`, `RelaxedScalarProximity`, `RelaxedPointDescriptiveProximity`), Hilbert envelope lobe amplitude `hilbertEnvelopeLobe`, and finite-window $L^2$ waveform energy `waveformEnergy` (with Hilbert-envelope integral identity `waveformEnergy_eq_half_integral_hilbertEnvelopeLobe_sq`).
   - Finite-window boundedness (`waveformEnergy_nonneg_and_bounded`, `waveformEnergy_le_span_mul_sq`, Lemma 6) and strict clock-tick variation for active continuous waveforms (`waveformEnergy_strictMono_of_active`, `waveformEnergy_ne_of_clockTick_ne`, Theorem 4), witnessed unconditionally by `waveformEnergy_sin_ne_of_ne`.
   - Quantized intra-frame and inter-frame lobe energy dissipation (`lobeEnergyDissipation`, `intraFrameEnergyDissipation`, `interFrameEnergyDissipation`), the two-way relaxed-proximity equivalence (`relaxedProximity_energy_iff_dissipation_lt`, Lemma 7), low-dissipation theorem for Hilbert-enveloped waveforms (`hilbertEnveloped_low_energyDissipation_of_relaxedProximity`, Theorem 5), and full verification of Tables 2–4 and Examples 4–5.
