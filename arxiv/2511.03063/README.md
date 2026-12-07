# A Tsallis-Entropy Lens on Genetic Variation (`arXiv:2511.03063v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, identities, bounds, canonical reductions, and regional attribution theorems in *A Tsallis-Entropy Lens on Genetic Variation* (`arXiv:2511.03063v2`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for Margarita Geleta, Daniel Mas Montserrat, and Alexander G. Ioannidis, *A Tsallis-Entropy Lens on Genetic Variation* (`arXiv:2511.03063v2`):

- **One-vs-Rest complement pooling (Sections 3.4 & 4.1, `Papers/arxiv_2511_03063/OvrAndLoo.lean`)**: Section 3.4 defines group $B$ as the haplotypes pooled from $\mathcal{R} \setminus \{c\}$ and uses equal group weights $w_A = w_B = 1/2$ so populations contribute as units rather than by sample size (with equal-count bootstrap down-sampling in Section 4.1). The formalization provides both general haplotype-count-weighted complement pooling (`weightedRestPooledFreq`, `weightedOvrPairFreq`, `weightedOvrAbsTsallisDiff`, `weightedOvrTsallisFStat`, and companion bounds/reductions for arbitrary weights $n_k \ge 0$ with $\sum_{k \in \mathcal{R} \setminus \{c\}} n_k > 0$) and the equal-population-weight specialization (`restPooledFreq`, `ovrTsallisFStat`), proving in `weightedRestPooledFreq_const_eq_restPooledFreq` that they agree whenever all populations in $\mathcal{R} \setminus \{c\}$ share the same positive haplotype count.
- **Positive-denominator condition (Eq. (6), `TsallisFStat.lean`, `OvrAndLoo.lean`)**: Equation (6) defines $F_q(\ell) = \Delta_q(\ell) / S_q^{\mathrm{total}}(\ell)$ when $S_q^{\mathrm{total}}(\ell) > 0$. Rigidity characterizations (`tsallisFStat_eq_zero_iff`, `tsallisFStat_eq_one_iff`, `weightedOvrTsallisFStat_eq_zero_iff`, `ovrTsallisFStat_eq_zero_iff`) explicitly assume positive total entropy, and the concrete attribution witness `exists_regional_driver_and_homogenizer` explicitly certifies strictly positive total entropy denominators on both the full 3-population region and the leave-one-out complement (using polymorphic complement frequencies). General `[0, 1]`/`[-1, 1]` bounds and algebraic identities (`tsallisFStat_nonneg`, `tsallisFStat_le_one`, `tsallisFStat_two_eq_wrightFst`, `looTsallisInfluence_mem_Icc`, `looTsallisInfluence_of_eq_rest_mean`, `looTsallisInfluence_pos_of_homogeneous_rest`) also hold at monomorphic points under Lean's totalized real division (`x / 0 = 0`).

## Source & Attribution

- **Title**: *A Tsallis-Entropy Lens on Genetic Variation*
- **Author(s)**: Margarita Geleta, Daniel Mas Montserrat, Alexander G. Ioannidis
- **Copyright**: Copyright © 2026 Margarita Geleta, Daniel Mas Montserrat, Alexander G. Ioannidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03063 (`arXiv:2511.03063v2`); DOI: https://doi.org/10.1109/ICASSP55912.2026.11461540; M. Geleta, D. M. Montserrat and A. G. Ioannidis, "A Tsallis-Entropy Lens on Genetic Variation," ICASSP 2026 - 2026 IEEE International Conference on Acoustics, Speech and Signal Processing (ICASSP), Barcelona, Spain, 2026, pp. 7447-7451
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

This formalization covers the mathematical theory in Sections 2 and 3 of `arXiv:2511.03063v2` (empirical data analyses of Oceanian/Southeast Asian haplotype panels and genealogical simulations in Section 4 are outside the scope of theorem formalization):

- **Biallelic Diversity Measures** (`Papers.arxiv_2511_03063.BinaryEntropy`): expected heterozygosity $H_e(p) = 2p(1 - p) = 1 - p^2 - (1 - p)^2$, natural-base biallelic Shannon entropy $H(\mathrm{Bern}(p))$, binary Tsallis $q$-entropy $S_q(\mathrm{Bern}(p))$, the l'Hôpital limit $\lim_{q \to 1} S_q(\mathrm{Bern}(p)) = H(\mathrm{Bern}(p))$, the quadratic identity $S_2(\mathrm{Bern}(p)) = H_e(p)$, non-negativity, boundary vanishing, and strict concavity on $[0, 1]$ for all $q > 0$.
- **Tsallis $q$-Entropy F-Statistic & Bounds** (`Papers.arxiv_2511_03063.TsallisFStat`): pooled allele frequency $\bar{p}$, weighted allele-frequency variance $\mathrm{Var}_w(p)$, Wright's heterozygosity partition $H_T - H_S = 2\,\mathrm{Var}_w(p)$ and fixation index $F_{\mathrm{ST}}$, per-locus totals $S_q^{\mathrm{total}}$ and $S_q^{\mathrm{within}}$, absolute $q$-differentiation $\Delta_q$, relative statistic $F_q$, genome-wide micro-averaged $F_q$, Jensen–Tsallis non-negativity $\Delta_q \ge 0$, $[0, 1]$ bounds $0 \le F_q \le 1$, equality rigidity characterizations, and the $q = 2$ reduction $F_2 = F_{\mathrm{ST}}$.
- **Shannon Differentiation & Mutual Information at $q = 1$** (`Papers.arxiv_2511_03063.ShannonMutualInfo`): construction of the joint allele–population probability distribution and measure $\rho_\ell$ on `Fin 2 × ι`, marginal identifications, and proofs that $\Delta_1(\ell) = I(X_\ell; Y) = H(X_\ell) - H(X_\ell \mid Y)$ equals both mutual information and weighted Jensen–Shannon divergence, so $F_1(\ell) = I(X_\ell; Y) / H(X_\ell)$.
- **One-vs-Rest (OVR) and Leave-One-Out (LOO) Attribution** (`Papers.arxiv_2511_03063.OvrAndLoo`): haplotype-count-weighted and equal-weight One-vs-Rest $F_q^{\mathrm{OVR}}$ ($[0, 1]$ bounds, zero-differentiation iff condition, $q = 2$ identity $\Delta_2^{\mathrm{OVR}} = \frac{1}{2}(p_A - p_B)^2$, and $q = 1$ reduction $\Delta_1^{\mathrm{OVR}} = D_{\mathrm{JS}}(\mathrm{Bern}(p_A) \parallel \mathrm{Bern}(p_B))$), regional $F_q^{(\mathcal{R})}$, Leave-One-Out influence $\Delta F_q(c) = F_q^{(\mathcal{R})} - F_q^{(\mathcal{R} \setminus \{c\})}$ ($[-1, 1]$ bounds, homogenizer theorem $\Delta F_q(c) \le 0$ when $c$ matches the complement mean, structure-driver theorem $\Delta F_q(c) > 0$ when $\mathcal{R} \setminus \{c\}$ is homogeneous and $c$ differs), and positive-denominator concrete 3-population, 2-locus panel instantiations.

## Module Map

- `Papers/arxiv_2511_03063/BinaryEntropy.lean` — Biallelic heterozygosity, Shannon entropy, Tsallis $q$-entropy, l'Hôpital limit at $q = 1$, and concavity on $[0, 1]$.
- `Papers/arxiv_2511_03063/TsallisFStat.lean` — Multi-population Tsallis $q$-entropy F-statistics, Jensen–Tsallis bounds, rigidity, and $q = 2$ reduction to Wright's $F_{\mathrm{ST}}$.
- `Papers/arxiv_2511_03063/ShannonMutualInfo.lean` — Joint allele–population distribution and $q = 1$ reduction to mutual information and weighted Jensen–Shannon divergence.
- `Papers/arxiv_2511_03063/OvrAndLoo.lean` — One-vs-Rest $F_q^{\mathrm{OVR}}$ (both haplotype-count-weighted and equal-weight), Leave-One-Out influence $\Delta F_q(c)$, and concrete panel witnesses.
