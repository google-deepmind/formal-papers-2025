# On the $L_2$-Discrepancy of Latin Hypercubes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Author:** Nicolas Nagel  
**Source:** `arXiv:2502.20828v1` (*Monatshefte für Mathematik*, 2025, DOI: `10.1007/s00605-025-02065-2`)

## Source & Attribution

- **Title**: *On the $L_2$-discrepancy of Latin hypercubes*
- **Author(s)**: Nicolas Nagel
- **Copyright**: Copyright © 2025 Nicolas Nagel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.20828 (`arXiv:2502.20828v1`); DOI: https://doi.org/10.1007/s00605-025-02065-2; Monatshefte für Mathematik (Rank #193)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the compiled content of `arXiv:2502.20828v1` in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Weighted $L_2$-discrepancies and Warnock formulas (Section 2):** star, extreme, and periodic $L_2$-discrepancies of finite signed-weight point sets $(X, w)$ in $[0, 1)^d$, compatibility with unweighted configurations `P : Fin N → Fin d → ℝ`, extreme-to-periodic domination, the weighted Lev geometric-shift identity, and Warnock's closed-form formulas.
- **Energy triples and row-sum excess decomposition (Section 2):** general energy triples $\mathcal{T} = (\eta_2^{\mathrm{p}}, \eta_1^{\mathrm{e}}, \eta_2^{\mathrm{e}})$, the canonical reflection-symmetric construction $\eta_2^{\mathrm{p}}(s, t) = \eta(|s - t|)$, extreme and periodic $\mathcal{T}$-energies on the discretized torus $G = \frac{1}{M}\{0, \dots, M-1\}^d$, constant-weight excess $\varepsilon_{\mathcal{T}}(w_r)$, and the exact quadratic row-sum excess formula $\varepsilon_{\mathcal{T}}(w) - \varepsilon_{\mathcal{T}}(w_r) = \sum_R g_R(w, r)\bigl(\sum_{x \in R} w(x) - r\bigr)$.
- **Weak Latin hypercubes, permutation sets, and Fourier lower bounds (Sections 1 & 3):** permutation sets $X(\sigma) \subseteq [0, 1)^2$, combinatorial and functional weak $M$-Latin hypercubes in $\{0, \dots, M-1\}^d$, exact $L_2^{\mathrm{per}}(X)^2 - 2^d L_2^{\mathrm{extr}}(X)^2$ identities for permutation sets, weak Latin hypercubes, and disjoint unions of weak Latin hypercubes, discrete Fourier diagonalization of canonical periodic $\mathcal{T}$-energies, Fourier discrepancy formulas, and matching periodic and extreme $L_2$-discrepancy lower bounds of order $N^{(d-2)/(d-1)}$.
- **Random weak Latin hypercubes and coordinate-permutation orbits (Section 4):** the exact two-point Hamming-distance marginal distribution over uniform random weak $M$-Latin hypercubes and over random coordinate permutations of a fixed weak Latin hypercube, exact expected periodic $\mathcal{T}$-energy and expected squared periodic $L_2$-discrepancy, simultaneous upper bounds on $L_2^{\mathrm{per}}(X)$ and $L_2^{\mathrm{extr}}(X)$ for $d \ge 4$ matching the leading constants of Section 3, and the $O_d(N^{(d-2)/(d-1)})$ rate bound for $d \ge 3$.

See [Formalization Notes](#formalization-notes) for a note on the constant-frequency term in Remark 3.6(ii).

## Section-to-Module Mapping

| Paper section | Module | Main results |
| :--- | :--- | :--- |
| Section 2 | `Papers/arxiv_2502_20828/WeightedDiscrepancy.lean` | `weightedLocalDiscrepancy`, `weightedL2StarDiscrepancySq_eq_warnock`, `weightedL2ExtremeDiscrepancySq_eq_warnock`, `weightedL2PeriodicDiscrepancySq_eq_warnock` |
| Section 2 & Section 3 (`\label{def:energy_triple}`–`\label{lem:excess_of_constant_weight}`) | `Papers/arxiv_2502_20828/EnergyTriple.lean` | `IsEnergyTriple`, `isEnergyTriple_canonicalEtp`, `excessEnergy_constRowWeight`, `periodicEnergy_canonicalEtp_eq_fourier` |
| Section 2 | `Papers/arxiv_2502_20828/TorusRowExcess.lean` | `TorusRow`, `torusRowSet`, `rowLinearForm`, `excessEnergy_sub_constRowWeight_eq`, `excessEnergy_eq_constRowWeight_of_rowSum` |
| Section 1 & Section 3 | `Papers/arxiv_2502_20828/WeakLatinHypercube.lean` | `IsWeakLatinHypercube`, `weakLHEquivFun`, `l2Periodic_sub_four_mul_extreme_permSet`, `l2Periodic_sub_extreme_of_weakLatinHypercube`, `l2Periodic_sub_extreme_of_union_weakLatinHypercube` |
| Section 3 | `Papers/arxiv_2502_20828/FourierLowerBound.lean` | `weightedL2PeriodicDiscrepancySq_discretizedTorus_eq_fourier`, `discrepancyEta_div_eq_cos_sum`, `periodicEnergy_permSet_eq`, `l2PeriodicDiscrepancySq_permSet_eq_fourier`, `l2PeriodicDiscrepancy_ge_of_weakLatinHypercube`, `l2ExtremeDiscrepancy_ge_of_weakLatinHypercube` |
| Section 4 | `Papers/arxiv_2502_20828/RandomWeakLatinHypercubeEnsemble.lean` | `weakLHFinset`, `permWeakLH`, `hammingPairProb`, `permWeakLHPairProb_eq_hammingPairProb`, `weakLHPairProb_eq_hammingPairProb` |
| Section 4 | `Papers/arxiv_2502_20828/RandomWeakLatinHypercube.lean` | `expectation_periodicEnergy_weakLH`, `expectation_l2PeriodicDiscrepancySq_weakLH`, `exists_weakLatinHypercube_discrepancy_le`, `exists_permWeakLH_discrepancy_le`, `exists_const_weakLatinHypercube_periodic_le` |
| Umbrella export | `Papers/arxiv_2502_20828.lean` | Public re-export of all seven modules |

## Formalization Notes

**Title:** On the $L_2$-discrepancy of Latin hypercubes  
**Author:** Nicolas Nagel  
**Source:** `arXiv:2502.20828v1` (*Monatshefte für Mathematik*, 2025, DOI: `10.1007/s00605-025-02065-2`; `sn-article.tex`)

---

### 1. Constant-Frequency Term in Remark 3.6(ii)

- **Compiled source location (`arXiv:2502.20828v1`):** Section 3, Remark 3.6(ii), `sn-article.tex`, lines 1006–1010:
  $$E_{\mathcal{T}}^{\mathrm{per}}(\sigma) = \frac{T^2}{M^2} + \frac{1}{M^2} \sum_{f_1, f_2 = 1}^{M-1} \lambda_{\mathbf{f}} \left|\sum_{m = 0}^{M-1} \exp\!\left(\frac{2\pi i}{M}[f_1 m + f_2 \sigma(m)]\right)\right|^2.$$
- **Mathematical note:** Specializing Theorem 3.4 to $d = 2$ and the indicator weight of a permutation set $X(\sigma) \subseteq \frac{1}{M}\{0, \dots, M-1\}^2$, the zero-frequency summand $\mathbf{f} = (0, 0)$ carries prefactor $M^{-2}$, eigenvalue $\lambda_{(0, 0)} = T^2$, and squared exponential sum $\bigl|\sum_{m=0}^{M-1} 1\bigr|^2 = M^2$. Multiplying these factors gives
  $$M^{-2} \cdot T^2 \cdot M^2 = T^2$$
  rather than $\frac{T^2}{M^2}$. The author's immediately following specialization to $L_2^{\mathrm{per}}(\sigma)^2$ (`sn-article.tex`, lines 1013–1015) already uses the $T^2$ constant term consistently: with $T = \frac{2M^2 + 1}{6M}$, subtracting $\frac{M^2}{9}$ from $T^2 = \frac{4M^4 + 4M^2 + 1}{36M^2}$ yields the stated leading term $\frac{1}{9} + \frac{1}{36M^2}$.
- **Lean counterexamples (genuine carriers satisfying all standing assumptions):**
  - `Papers.arxiv_2502_20828.periodicEnergy_permSet_ne_div_sq` (`Papers/arxiv_2502_20828/FourierLowerBound.lean`): for every reflection-symmetric profile $\eta$ on $(0, 1)$, every $M \ge 2$ with $T(M) \neq 0$, and every permutation $\sigma \in S_M$, the expression with leading term $T^2 / M^2$ strictly disagrees with $E_{\mathcal{T}}^{\mathrm{per}}(\sigma)$.
  - `Papers.arxiv_2502_20828.periodicEnergy_discrepancyEta_permSet_ne_div_sq` and `Papers.arxiv_2502_20828.periodicEnergy_discrepancyEta_permSet_refl_two_ne_div_sq` (`Papers/arxiv_2502_20828/FourierLowerBound.lean`): concrete specialization to the canonical discrepancy profile $\eta(s) = \frac{1}{2} - s + s^2$ for all $M \ge 2$ and explicitly at $M = 2$, $\sigma = \mathrm{id}$.
- **Repaired Lean statement:**
  - `Papers.arxiv_2502_20828.periodicEnergy_permSet_eq` (`Papers/arxiv_2502_20828/FourierLowerBound.lean`) proves the exact identity with leading term `energyRowSum (canonicalEtp η) M ^ 2`, and `Papers.arxiv_2502_20828.l2PeriodicDiscrepancySq_permSet_eq_fourier` derives the downstream periodic $L_2$-discrepancy expansion of Remark 3.6(ii) verbatim.
