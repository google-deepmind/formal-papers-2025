# Proximal and Descriptive Topological Rings: Structure and Properties

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

> Maram Almahariq,
> *Proximal and Descriptive Topological Rings: Structure and Properties*,
> `arXiv:2509.01466v1` (`arXiv:2509.01466v1`, staged LaTeX source in
> `main.tex`).

## Formalization Notes

See `## Formalization Notes`.

This document records statement discrepancies identified in the compiled LaTeX source
`main.tex` (`arXiv:2509.01466v1`, Maram Almahariq, *Proximal and
Descriptive Topological Rings: Structure and Properties*), together with compiling Lean 4
counterexamples and repairs in `Papers/arxiv_2509_01466/`.

## Source & Attribution

- **Title**: *Proximal and Descriptive Topological Rings: Structure and Properties*
- **Author(s)**: Maram Almahariq
- **Copyright**: Copyright © 2025 Maram Almahariq (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.01466 (`arXiv:2509.01466v1`); arXiv math.AT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Upstream Foundations

All compiled definitions, examples, lemmas, propositions, corollaries, and theorems in
`main.tex` (`arXiv:2509.01466v1`, Sections 1–4) are formalized in
Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s
and no additional axioms. Two statement discrepancies in Subsection 3.1 (Examples 1 and 2) are
accompanied by compiling Lean counterexamples and positive repairs in
`## Formalization Notes`.

Foundational Čech proximity spaces, induced Čech closure operators and topologies, proximally
continuous maps, proximal homeomorphisms, Leader binary and indexed product proximities, proximal
additive groups, and feature-induced descriptive proximities are imported directly from:

- `PaperLib.Topology.Proximity.Cech` (`CechProximity`, `CechProximity.closure`,
  `CechProximity.toTopologicalSpace`, `CechProximity.IsProximalContinuous`,
  `CechProximity.IsProximalHomeomorph`, `ProximalEquiv`)
- `PaperLib.Topology.Proximity.Product` (`CechProximity.prod`, `CechProximity.pi`)
- `PaperLib.Topology.Proximity.Group` (`CechProximity.IsAddProximalGroup`,
  `CechProximity.not_isAddProximalGroup_discrete_int`)
- `PaperLib.Topology.Proximity.Descriptive` (`CechProximity.ofFeature`,
  `CechProximity.isProximalContinuous_ofFeature_iff_forall_eq`)

## Module Overview

Entry point: `Papers.arxiv_2509_01466` (`Papers/arxiv_2509_01466.lean`).

| Module | Paper Section | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2509_01466/ProximalRing.lean` | Section 2 & Subsection 3.1 | Proximal additive groups (`Definition 2`, via `CechProximity.IsAddProximalGroup`), proximal rings (`Definition 3`), pointwise subset operations (`Definition 4`), `Example 1` counterexample and valid proximal ring instances (plus non-indiscrete `ZMod 2` witness and infinite discrete `ℤ` counterexample), proximal subrings (`Definition 5`), translation and dilation continuity/homeomorphism (`Lemmas 1–2`, `Corollary 1`), right/left/two-sided invertibility (`Theorems 1–2`), two-sided and swapped multiplication (`Propositions 1–2`), closedness preservation (`Propositions 3–4`, `Corollary 2`), and direct products (`Proposition 5`, `Corollary 3`). |
| `Papers/arxiv_2509_01466/ProximalFieldAndModule.lean` | Subsection 3.1 | Proximal fields (`Definition 6`), `Example 2` Euclidean metric proximity counterexamples (addition and multiplication under Leader product, multiplication even under metric product, and inversion on $\mathbb{R}^*$) plus bounded-away-from-zero and indiscrete/finite repairs, proximal modules (`Definition 7`), scalar multiplication continuity/homeomorphism (`Lemma 3`), and direct products of proximal modules (`Proposition 6`). |
| `Papers/arxiv_2509_01466/DescriptiveRing.lean` | Section 2 & Subsection 3.2 | Descriptive proximity spaces (via `CechProximity.ofFeature`), descriptive continuity, descriptive homeomorphisms, descriptive additive groups (`Section 2`), automatic finite-range theorem (`IsDescriptiveAddGroup.finite_range`), descriptive rings (`Definition 8`), the 4-element ribbon-complex Boolean ring (`Example 3`, `Figure 1`), translation and unit-multiplication descriptive homeomorphisms (`Lemma 4`), closedness preservation (`Proposition 7`), unconditional finite direct products (`Proposition 8`), descriptive fields (`Definition 9`), and descriptive modules (`Definition 10`). |

## Source Correspondence

| Compiled Source Item (`arXiv:2509.01466v1`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2, closure & `Definitions 1–2` (`lines 147–171`) | `CechProximity.closure`, `CechProximity.IsProximalContinuous`, `CechProximity.IsProximalHomeomorph`, `ProximalEquiv`, `Papers.arxiv_2509_01466.IsProximalAddGroup` (`= CechProximity.IsAddProximalGroup`) |
| Section 2, descriptive space, `des.con`, `des.homo`, descriptive group (`lines 162, 172`) | `Papers.arxiv_2509_01466.descriptive` (`= CechProximity.ofFeature`), `Papers.arxiv_2509_01466.IsDescriptiveContinuous`, `Papers.arxiv_2509_01466.IsDescriptiveHomeomorph`, `Papers.arxiv_2509_01466.IsDescriptiveAddGroup`, `Papers.arxiv_2509_01466.IsDescriptiveAddGroup.finite_range` |
| Subsection 3.1, Definition 3 (`lines 180–192`) | `Papers.arxiv_2509_01466.IsProximalRing` |
| Subsection 3.1, Definition 4 (`lines 194–197`) | `Papers.arxiv_2509_01466.setAdd`, `Papers.arxiv_2509_01466.setMul`, `Papers.arxiv_2509_01466.setNeg`, `Papers.arxiv_2509_01466.setSub` |
| Subsection 3.1, Example 1 `\label{Ex: real number}` (`lines 200–208`) | `Papers.arxiv_2509_01466.not_exists_cechProximity_relSubsetReal`, `Papers.arxiv_2509_01466.setAdd_subset_setAdd_of_subset`, `Papers.arxiv_2509_01466.setMul_subset_setMul_of_subset`, `Papers.arxiv_2509_01466.setNeg_subset_setNeg_of_subset`, `Papers.arxiv_2509_01466.isProximalRing_indiscrete_real`, `Papers.arxiv_2509_01466.isProximalRing_discrete_of_finite`, `Papers.arxiv_2509_01466.isProximalRing_discrete_zmod_two`, `Papers.arxiv_2509_01466.not_isProximalRing_discrete_int` |
| Subsection 3.1, Definition 5 (`lines 210–216`) | `Papers.arxiv_2509_01466.IsProximalRing.subring`, `Papers.arxiv_2509_01466.isProximalRing_int_indiscrete` |
| Subsection 3.1, Lemma 1 `\label{lem:boxplus}` (`lines 217–232`) | `Papers.arxiv_2509_01466.IsProximalRing.isProximalHomeomorph_addRight`, `Papers.arxiv_2509_01466.IsProximalRing.isProximalHomeomorph_addLeft` |
| Subsection 3.1, Lemma 2 `\label{lem:sigma}` (`lines 234–243`) | `Papers.arxiv_2509_01466.IsProximalRing.isProximalContinuous_mulLeft`, `Papers.arxiv_2509_01466.IsProximalRing.isProximalContinuous_mulRight` |
| Subsection 3.1, Corollary 1 `\label{Cor:homo}` (`lines 247–256`) | `Papers.arxiv_2509_01466.IsProximalRing.isProximalHomeomorph_mulLeft`, `Papers.arxiv_2509_01466.IsProximalRing.isProximalHomeomorph_mulRight` |
| Subsection 3.1, Theorem 1 `\label{the:rightinvertible}` (`lines 258–271`) | `Papers.arxiv_2509_01466.IsProximalRing.exists_mul_eq_one_of_isProximalHomeomorph_mulLeft`, `Papers.arxiv_2509_01466.IsProximalRing.exists_mul_eq_one_ne_zero_of_mulLeft` |
| Subsection 3.1, Theorem 2 `\label{the:leftinvetible}` (`lines 273–279`) | `Papers.arxiv_2509_01466.IsProximalRing.exists_mul_eq_one_of_isProximalHomeomorph_mulRight`, `Papers.arxiv_2509_01466.IsProximalRing.exists_mul_eq_one_ne_zero_of_mulRight`, `Papers.arxiv_2509_01466.IsProximalRing.isUnit_of_isProximalHomeomorph_mul` |
| Subsection 3.1, Proposition 1 (`lines 281–288`) | `Papers.arxiv_2509_01466.IsProximalRing.isProximalContinuous_mulLeft_mulRight` |
| Subsection 3.1, Proposition 2 (`lines 289–318`) | `Papers.arxiv_2509_01466.IsProximalRing.isProximalContinuous_mul_swap` |
| Subsection 3.1, Proposition 3 `\label{prop:closed}` (`lines 319–331`) | `Papers.arxiv_2509_01466.IsProximalRing.isClosed_setAdd_singleton_left`, `Papers.arxiv_2509_01466.IsProximalRing.isClosed_setAdd_singleton_right` |
| Subsection 3.1, Corollary 2 (`lines 332–338`) | `Papers.arxiv_2509_01466.IsProximalRing.isClosed_setSub_singleton_left` |
| Subsection 3.1, Proposition 4 (`lines 339–352`) | `Papers.arxiv_2509_01466.IsProximalRing.isClosed_setMul_singleton_left`, `Papers.arxiv_2509_01466.IsProximalRing.isClosed_setMul_singleton_right` |
| Subsection 3.1, Proposition 5 (`lines 353–365`) | `Papers.arxiv_2509_01466.IsProximalRing.prod` |
| Subsection 3.1, Corollary 3 `\label{cor:directproduct}` (`lines 366–371`) | `Papers.arxiv_2509_01466.IsProximalRing.pi` |
| Subsection 3.1, Definition 6 (`lines 372–377`) | `Papers.arxiv_2509_01466.IsProximalField`, `Papers.arxiv_2509_01466.IsProximalField.isProximalHomeomorph_invSubtype` |
| Subsection 3.1, Example 2 (`lines 378–389`) | `Papers.arxiv_2509_01466.euclProximityReal`, `Papers.arxiv_2509_01466.not_isProximalContinuous_add_euclProximityReal`, `Papers.arxiv_2509_01466.not_isProximalAddGroup_euclProximityReal`, `Papers.arxiv_2509_01466.isProximalContinuous_add_metricProd_euclProximityReal`, `Papers.arxiv_2509_01466.prod_euclProximityReal_ne_metricProd`, `Papers.arxiv_2509_01466.not_isProximalContinuous_mul_euclProximityReal`, `Papers.arxiv_2509_01466.not_isProximalContinuous_mul_metricProd_euclProximityReal`, `Papers.arxiv_2509_01466.not_isProximalRing_euclProximityReal`, `Papers.arxiv_2509_01466.disjoint_and_iInf_edist_eq_zero_invCounter`, `Papers.arxiv_2509_01466.not_isProximalContinuous_inv_euclProximityReal`, `Papers.arxiv_2509_01466.not_isProximalField_euclProximityReal`, `Papers.arxiv_2509_01466.isProximalContinuous_neg_euclProximityReal`, `Papers.arxiv_2509_01466.isProximalContinuous_inv_boundedBelow_euclProximityReal`, `Papers.arxiv_2509_01466.isProximalField_indiscrete_real` |
| Subsection 3.1, Definition 7 (`lines 390–401`) | `Papers.arxiv_2509_01466.IsProximalModule`, `Papers.arxiv_2509_01466.IsProximalRing.toIsProximalModule_self`, `Papers.arxiv_2509_01466.isProximalModule_indiscrete`, `Papers.arxiv_2509_01466.isProximalModule_discrete_of_finite` |
| Subsection 3.1, Lemma 3 (`lines 405–418`) | `Papers.arxiv_2509_01466.IsProximalModule.isProximalContinuous_smulRight`, `Papers.arxiv_2509_01466.IsProximalModule.isProximalContinuous_smulLeft`, `Papers.arxiv_2509_01466.IsProximalModule.isProximalHomeomorph_smulLeft` |
| Subsection 3.1, Proposition 6 (`lines 419–425`) | `Papers.arxiv_2509_01466.IsProximalModule.pi` |
| Subsection 3.2, Definition 8 (`lines 428–440`) | `Papers.arxiv_2509_01466.IsDescriptiveRing`, `Papers.arxiv_2509_01466.IsDescriptiveRing.finite_range`, `Papers.arxiv_2509_01466.isDescriptiveRing_of_congruence_of_finiteRange`, `Papers.arxiv_2509_01466.isDescriptiveRing_iff_congruence_and_finiteRange` |
| Subsection 3.2, Example 3 & Figure 1 `\label{fig:Ribbon complex}` (`lines 442–494`) | `Papers.arxiv_2509_01466.RibbonComplex`, `Papers.arxiv_2509_01466.RibbonComplex.instCommRing`, `Papers.arxiv_2509_01466.RibbonComplex.beta`, `Papers.arxiv_2509_01466.RibbonComplex.not_rel_descriptive_rbA_rbB`, `Papers.arxiv_2509_01466.RibbonComplex.isDescriptiveRing_of_injective`, `Papers.arxiv_2509_01466.RibbonComplex.isDescriptiveRing_beta` |
| Subsection 3.2, Lemma 4 (`lines 498–510`) | `Papers.arxiv_2509_01466.IsDescriptiveRing.isDescriptiveHomeomorph_addRight`, `Papers.arxiv_2509_01466.IsDescriptiveRing.isDescriptiveHomeomorph_addLeft`, `Papers.arxiv_2509_01466.IsDescriptiveRing.isDescriptiveHomeomorph_mulLeft`, `Papers.arxiv_2509_01466.IsDescriptiveRing.isDescriptiveHomeomorph_mulRight` |
| Subsection 3.2, Proposition 7 (`lines 511–520`) | `Papers.arxiv_2509_01466.IsDescriptiveRing.isClosed_setAdd_singleton_left`, `Papers.arxiv_2509_01466.IsDescriptiveRing.isClosed_setSub_singleton_left`, `Papers.arxiv_2509_01466.IsDescriptiveRing.isClosed_setMul_singleton_left`, `Papers.arxiv_2509_01466.IsDescriptiveRing.isClosed_setMul_singleton_right` |
| Subsection 3.2, Proposition 8 (`lines 522–524`) | `Papers.arxiv_2509_01466.IsDescriptiveRing.pi_cech`, `Papers.arxiv_2509_01466.IsDescriptiveRing.prod`, `Papers.arxiv_2509_01466.IsDescriptiveRing.pi` |
| Subsection 3.2, Definition 9 (`lines 526–534`) | `Papers.arxiv_2509_01466.IsDescriptiveField`, `Papers.arxiv_2509_01466.IsDescriptiveField.isDescriptiveHomeomorph_invSubtype`, `Papers.arxiv_2509_01466.isDescriptiveField_zmod_two` |
| Subsection 3.2, Definition 10 (`lines 535–547`) | `Papers.arxiv_2509_01466.IsDescriptiveModule`, `Papers.arxiv_2509_01466.IsDescriptiveModule.isDescriptiveContinuous_smulRight`, `Papers.arxiv_2509_01466.IsDescriptiveModule.isDescriptiveHomeomorph_smulLeft`, `Papers.arxiv_2509_01466.IsDescriptiveModule.pi_cech`, `Papers.arxiv_2509_01466.IsDescriptiveModule.pi`, `Papers.arxiv_2509_01466.RibbonComplex.isDescriptiveModule_beta` |

## 1. Subsection 3.1, Example 1 (`\label{Ex: real number}`, `lines 200–208`)

- **Compiled source statement**: On the ring $(\mathbb{R}, +, \cdot)$, the author defines a
  relation $\zeta$ on subsets of $\mathbb{R}$ by
  $$\mathcal{W} \,\zeta\, \mathcal{K} \iff \mathcal{W} \subseteq \mathcal{K}$$
  and states that $(\mathbb{R}, +, \cdot, \zeta)$ is a proximal ring ($\boldsymbol{P\mathcal{R}}_\zeta$),
  verifying that pointwise addition, multiplication, and negation preserve subset inclusion.
- **Note**: While pointwise addition, multiplication, and negation on $\mathbb{R}$ do
  preserve subset inclusion, the relation $\mathcal{W} \subseteq \mathcal{K}$ is not a Čech
  proximity relation (`CechProximity ℝ`):
  1. **Symmetry fails**: $\{0\} \subseteq \{0, 1\}$, whereas $\{0, 1\} \nsubseteq \{0\}$.
  2. **Nonemptiness of proximal sets fails**: $\emptyset \subseteq \{0\}$, whereas any two
     Čech-proximal sets must be nonempty.
  3. **Right union distributivity fails**: $\{0, 1\} \subseteq \{0\} \cup \{1\}$, whereas
     $\{0, 1\} \nsubseteq \{0\}$ and $\{0, 1\} \nsubseteq \{1\}$.
  4. **Proximity of overlapping sets fails**: $\{0, 1\} \cap \{1, 2\} = \{1\} \neq \emptyset$,
     yet $\{0, 1\} \nsubseteq \{1, 2\}$.
- **Lean counterexamples and repair (`Papers/arxiv_2509_01466/ProximalRing.lean`)**:
  - `Papers.arxiv_2509_01466.not_symm_relSubsetReal`
  - `Papers.arxiv_2509_01466.not_nonempty_of_relSubsetReal`
  - `Papers.arxiv_2509_01466.not_union_iff_relSubsetReal`
  - `Papers.arxiv_2509_01466.not_rel_of_inter_nonempty_relSubsetReal`
  - `Papers.arxiv_2509_01466.not_exists_cechProximity_relSubsetReal`
  - Positive subset-inclusion preservation:
    `Papers.arxiv_2509_01466.setAdd_subset_setAdd_of_subset`,
    `Papers.arxiv_2509_01466.setMul_subset_setMul_of_subset`,
    `Papers.arxiv_2509_01466.setNeg_subset_setNeg_of_subset`.
  - Valid proximal ring instances: `Papers.arxiv_2509_01466.isProximalRing_indiscrete_real`
    (for the indiscrete Čech proximity on $\mathbb{R}$) and
    `Papers.arxiv_2509_01466.isProximalRing_discrete_of_finite` (for the discrete Čech proximity
    on any finite ring).

## 2. Subsection 3.1, Example 2 (`lines 378–389`)

- **Compiled source statement**: Endowing the field $(\mathbb{R}, +, \cdot)$ with the Euclidean
  metric proximity $\mathcal{W} \,\zeta\, \mathcal{K} \iff D(\mathcal{W}, \mathcal{K}) = 0$, the
  author states that $(\mathbb{R}, +, \cdot, \zeta)$ is a proximal field ($\boldsymbol{P\mathcal{F}}_\zeta$),
  deducing from $D(\mathcal{W}, \mathcal{K}) = 0$ that there exist $\mathfrak{w} \in \mathcal{W}$
  and $\mathfrak{k} \in \mathcal{K}$ with $|\mathfrak{w} - \mathfrak{k}| = 0$, and concluding
  that multiplicative inversion $w \mapsto w^{-1}$ on $\mathbb{R}^*$ is proximally continuous.
- **Note**: For the Euclidean metric proximity `euclProximityReal`, proximal continuity
  between metric proximities is equivalent to uniform continuity (and the Leader product of two
  non-compact metric proximities is strictly coarser than the product metric proximity), causing
  addition, multiplication, and inversion to fail:
  1. **Zero infimum distance does not imply intersection (`line 385`)**: For the disjoint
     asymptotic sequences $\mathcal{W} = \{1/(2(n+1)) : n \in \mathbb{N}\}$ and
     $\mathcal{K} = \{1/(2(n+1)+1) : n \in \mathbb{N}\}$ in $\mathbb{R}^*$, one has
     $\inf_{x \in \mathcal{W}, y \in \mathcal{K}} \operatorname{edist}(x, y) = 0$ even though
     $\mathcal{W} \cap \mathcal{K} = \emptyset$.
  2. **Inversion is not proximally continuous on $\mathbb{R}^*$**: Under $w \mapsto w^{-1}$, the
     two proximally near subsets $\mathcal{W}$ and $\mathcal{K}$ above map to $\{2(n+1)\}$ and
     $\{2(n+1)+1\}$, which are at Euclidean distance $1$, so $(\mathbb{R}, +, \cdot, \zeta)$ is
     not a proximal field.
  3. **Multiplication is not proximally continuous on $\mathbb{R} \times \mathbb{R}$**: Under both
     the Leader product proximity `euclProximityReal.prod euclProximityReal` and the product metric
     proximity `EfremovicProximity.ofPseudoEMetricSpace (ℝ × ℝ)`, the sets
     $A = \{(n+1, 0) : n \in \mathbb{N}\}$ and $B = \{(n+1, 1/(n+1)) : n \in \mathbb{N}\}$ are
     proximally near, yet $(x, y) \mapsto x \cdot y$ maps $A$ to $\{0\}$ and $B$ to $\{1\}$, so
     $(\mathbb{R}, +, \cdot, \zeta)$ is not a proximal ring under either product proximity.
  4. **Addition fails under the Leader product proximity (though it holds under the product metric
     proximity)**: With respect to `euclProximityReal.prod euclProximityReal`, the sets
     $A = \{(n, -n) : n \in \mathbb{N}\}$ and $B = \{(n, -m) : n, m \in \mathbb{N},\; n \neq m\}$
     are proximally near, yet $(x, y) \mapsto x + y$ maps $A$ to $\{0\}$ and $B$ into
     $\mathbb{Z} \setminus \{0\}$ (at distance $\ge 1$ from $0$). By contrast, addition is
     proximally continuous with respect to the product metric proximity on $\mathbb{R} \times
     \mathbb{R}$, showing that `euclProximityReal.prod euclProximityReal` strictly differs from the
     product metric proximity.
- **Lean counterexamples and repair (`Papers/arxiv_2509_01466/ProximalFieldAndModule.lean`)**:
  - `Papers.arxiv_2509_01466.disjoint_and_iInf_edist_eq_zero_invCounter`
  - `Papers.arxiv_2509_01466.not_isProximalContinuous_inv_euclProximityReal`
  - `Papers.arxiv_2509_01466.not_isProximalField_euclProximityReal`
  - `Papers.arxiv_2509_01466.not_isProximalContinuous_mul_euclProximityReal`
  - `Papers.arxiv_2509_01466.not_isProximalContinuous_mul_metricProd_euclProximityReal`
  - `Papers.arxiv_2509_01466.not_isProximalRing_euclProximityReal`
  - `Papers.arxiv_2509_01466.not_isProximalContinuous_add_euclProximityReal`
  - `Papers.arxiv_2509_01466.not_isProximalAddGroup_euclProximityReal`
  - `Papers.arxiv_2509_01466.prod_euclProximityReal_ne_metricProd`
  - Positive repairs: `Papers.arxiv_2509_01466.isProximalContinuous_add_metricProd_euclProximityReal`
    (addition is proximally continuous under the product metric proximity on $\mathbb{R} \times
    \mathbb{R}$), `Papers.arxiv_2509_01466.isProximalContinuous_neg_euclProximityReal`
    (negation is proximally continuous for `euclProximityReal`),
    `Papers.arxiv_2509_01466.isProximalContinuous_inv_boundedBelow_euclProximityReal` (inversion
    is proximally continuous on $\{x \in \mathbb{R} \mid c \le |x|\}$ for every $c > 0$), and
    `Papers.arxiv_2509_01466.isProximalField_indiscrete_real` ($(\mathbb{R}, +, \cdot)$ with the
    indiscrete Čech proximity is a proximal field).
