# Formalization of *Topological Cones and Positively Polarizable Hyperbolic Norms* (`arXiv:2508.17052v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors:** Ethan Kharitonov and Argam Ohanyan
* **Title:** *Topological cones and positively polarizable hyperbolic norms*
* **Source:** `arXiv:2508.17052v2` (`arXiv:2508.17052v2`; published in *Monatshefte für Mathematik*, DOI: `10.1007/s00605-026-02238-7`)
* **Umbrella module:** `Papers.arxiv_2508_17052` (`Papers/arxiv_2508_17052.lean`)

## Source & Attribution

- **Title**: *Topological cones and positively polarizable hyperbolic norms*
- **Author(s)**: Ethan Kharitonov, Argam Ohanyan
- **Copyright**: Copyright © 2026 Ethan Kharitonov, Argam Ohanyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17052 (`arXiv:2508.17052v2`); DOI: https://doi.org/10.1007/s00605-026-02238-7; *Monatshefte für Mathematik*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, remark, example, lemma, proposition, theorem, and corollary in Sections 2 and 3 of `arXiv:2508.17052v2` (`Hypnorm.tex`, including the cited cone-polarization argument from Beran et al., `arXiv:2408.15968`, Lemma A.12) is proved faithfully in `namespace Papers.arxiv_2508_17052` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero unproven conjecture hypotheses. All vector-space and Lorentzian results are formulated without finite-dimensionality restrictions. Section 1 (Introduction) and Section 4 (Outlook and open problems) consist of narrative overview and informal open directions without formal theorem statements.

## Section-to-Module Mapping

| Paper Section | Module | Main Contents |
| :--- | :--- | :--- |
| Section 2.1 | `Papers/arxiv_2508_17052/LinearCones.lean` | Totally ordered fields (`Remark 2.2`), sign decomposition, linear cones over $\mathbb{K}$, proper (`IsZeroSumFree`) cones, $\mathbb{K}_+$-linear maps, universal property and uniqueness of spans (`Lemma 2.6`), construction and structure of $\mathrm{span}(F)$ on `Algebra.GrothendieckAddGroup F` (`Theorem 2.7`), ambient `PointedCone` span equivalences |
| Section 2.2 | `Papers/arxiv_2508_17052/TopologicalCones.lean` | Order-topological fields, topological linear cones, small solution sets (`Lemma 2.10`), universal TVS topology `univTopology`, uniqueness, and reflective adjunction (`Theorem 2.11`, `Definition 2.12`), finest-TVS and topological-embedding characterizations (`Corollary 2.14`, `Lemma 2.16`, `Proposition 2.17`), empty interior of the nonnegative cone in $\ell^1(\mathbb{R})$ (`Example 2.18`), comparison with `quotTopology` (`Proposition 2.19`) |
| Sections 2.3 & 3.3 | `Papers/arxiv_2508_17052/ConeNormExtension.lean` | Seminorm uniformities and topologies, norm extension `coneNormExt` ($\tilde{\mathbf{n}}$, `Proposition 2.20`), agreement $\tilde{\mathbf{n}}|_F = \mathbf{n}|_F$ (`Lemma 2.22`), equivalence of $\tilde{\mathbf{n}}$ and $\mathbf{n}$ when $\mathrm{Int}_{\tau_{\mathbf{n}}}(F) \neq \emptyset$ (`Lemma 3.32`) |
| Sections 2.3 & 3.3 | `Papers/arxiv_2508_17052/NormedCones.lean` | Norm-induced subspace topology on $F$, unconditional chain $\tau_{\mathbf{n}} \subseteq \tau_{\mathrm{univ}} \subseteq \tau_{\mathrm{quot}} \subseteq \tau_{\tilde{\mathbf{n}}}$, sharp equality characterization, nonempty-interior coincidence $\tau_{\mathbf{n}} = \tau_{\mathrm{univ}} = \tau_{\mathrm{quot}} = \tau_{\tilde{\mathbf{n}}}$ (`Theorem 2.21` and `Lemma 3.33`), and sharpness witness on `ℕ →₀ ℝ` showing necessity of nonempty interior |
| Section 3.1 | `Papers/arxiv_2508_17052/HyperbolicNorms.lean` | `HyperbolicNorm` on real cones, Minkowski $p$-cones on $\mathbb{R} \times \mathbb{R}^n$ (`Example 3.2(i)`), hyperbolic $L^q$-norms on $L^0_+(\mu)$ for $0 \neq q < 1$ (`Example 3.2(ii)`), positive polarizability (`Definition 3.3`), cone polarization and unique symmetric bilinear extension `inducedBilin` (`Proposition 3.4`), reverse Cauchy–Schwarz (`Lemma 3.5`), non-degeneracy (`Theorem 3.6`), algebraic core `coneCore` (`Definition 3.21`) |
| Sections 3.2 & 3.3 | `Papers/arxiv_2508_17052/LorentzianSpaces.lean` | Infinite-dimensional Lorentzian bilinear forms (`IsLorentzian`, `Definition 3.7`), orthogonal Lorentz decompositions (`Proposition 3.8`), Wick-rotation inner product and norm (`Definition 3.9`), causal/future/past/dual sets, reverse Cauchy–Schwarz on future cones (`Lemma 3.13`, `Lemma 3.15`), proper-future characterization (`Proposition 3.19`), Householder Lorentz reflections, `IsLorentzHilbert` (`Definition 3.26`), Krein decompositions, `IsSeqForwardComplete` and `IsSeqBackwardComplete` (`Definition 3.28`) |
| Section 3.2 | `Papers/arxiv_2508_17052/InducedLorentzian.lean` | Causal future/past inclusions, future cones as hyperbolically normed cones spanning $V$ (`Proposition 3.16`), automatic non-triviality and strict hyperbolicity for Lorentzian spans, strict positivity on topological interiors (`Lemma 3.20`), three sufficient criteria for Lorentzianity (`Theorem 3.22`), future cones via causal self-duality (`Proposition 3.25`) |
| Section 3.3 | `Papers/arxiv_2508_17052/OrderCompleteness.lean` | Cone partial order `conePartialOrder`, Wick-rotation nonnegativity and norm monotonicity on $F$ (`Lemma 3.29`, `Corollary 3.30`), equivalence of sequential forward and backward completeness with Lorentz–Hilbertianity (`Theorem 3.34`), infinite-dimensional $\mathbb{R} \times \ell^2(\mathbb{N})$ model instantiating all main hypotheses simultaneously |

## Formalization Notes

None.
