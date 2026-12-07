# Formalization of `arXiv:2512.07227`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Disjointly almost trivial unbounded functionals** by Konstantin Storozhuk.

## Source & Attribution

- **Title**: Disjointly almost trivial unbounded functionals
- **Author**: Konstantin Storozhuk
- **Source**: [arXiv:2512.07227v1](https://arxiv.org/abs/2512.07227) (`arXiv:2512.07227`, dated `2025-12-08`, `main.tex`, as recorded in `SOURCE_LICENSE.txt`)
- **Copyright**: Copyright © 2025 Konstantin Storozhuk (retained under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [License Deed](https://creativecommons.org/licenses/by/4.0/) | [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 legal code, the source work and this adapted formalization are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2512_07227.lean` and `Papers/arxiv_2512_07227/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint.
- **Non-Endorsement**: Neither the original author nor the licensors endorse this adapted work or its maintainers.

## Scope

This formalization covers all formal definitions, theorems, proofs, and remarks in `arXiv:2512.07227` (`main.tex`):

- **Theorem 1** (existence of a vector subspace $V_{\mathcal{F}} \subseteq l_p(\mathbb{N})$ of continuum/infinite codimension containing all but at most one element of every disjoint family, via free ultrafilters and exponential sequences $x^\alpha = (2^{n\alpha})$ for $\alpha < 0$),
- **Remark 1** (containment of finitely supported sequences and norm-density of $V_{\mathcal{F}}$ for $1 \le p < \infty$),
- **Remark 2** (extension of the construction and continuum codimension bound to function spaces $l_p(\alpha)$ on arbitrary infinite index sets $\alpha$),
- **Remark 3** (behavior for non-free ultrafilters $\mathcal{F} = \mathrm{pure}(n_0)$: closed coordinate-evaluation kernel of codimension $1$),
- **Theorem 2** (existence of an unbounded linear functional $h : l_p \to \mathbb{R}$ vanishing on all but at most one member of every disjoint family, both on $\mathbb{N}$ and on arbitrary infinite index sets $\alpha$),
- **Remark 4** (discontinuity of every nontrivial functional vanishing on $V_{\mathcal{F}}$ for $1 \le p < \infty$, contrasted with the continuous nontrivial $\mathcal{F}$-ultralimit functional on $l_\infty$ vanishing on $V_{\mathcal{F}}$).

Note on Remark 2: on an arbitrary infinite index type $\alpha$, pushing forward the exponential sequences from $\mathbb{N}$ along an injection $e : \mathbb{N} \hookrightarrow \alpha$ requires a free ultrafilter concentrating on $\mathrm{range}(e)$ (such as the pushforward $\mathcal{F}_0.\mathrm{map}(e)$ of a free ultrafilter on $\mathbb{N}$). Every infinite type $\alpha$ admits such free ultrafilters, yielding the subspace of continuum/infinite codimension claimed in Remark 2.

## Module and Source Map

| Source section / statement | Lean module | Main declarations |
|:--- |:--- |:--- |
| Proof of Theorem 1 ($V_{\mathcal{F}}$, subspace laws, disjointness exception-one) | `Papers/arxiv_2512_07227/UltrafilterSubspace.lean` | `Papers.arxiv_2512_07227.lp.ultrafilterZeroSubmodule`, `Papers.arxiv_2512_07227.lp.mem_ultrafilterZeroSubmodule_iff`, `Papers.arxiv_2512_07227.lp.mem_ultrafilterZeroSubmodule_iff_support_notMem`, `Papers.arxiv_2512_07227.lp.disjoint_iff_forall_eq_zero`, `Papers.arxiv_2512_07227.lp.disjoint_iff_disjoint_support`, `Papers.arxiv_2512_07227.lp.mem_ultrafilterZeroSubmodule_or_of_disjoint`, `Papers.arxiv_2512_07227.lp.subsingleton_diff_ultrafilterZeroSubmodule`, `Papers.arxiv_2512_07227.lp.subsingleton_diff_ultrafilterZeroSubmodule_of_support`, `Papers.arxiv_2512_07227.lp.subsingleton_notMem_ultrafilterZeroSubmodule_indexed` |
| Remark 1 (finite support and density for $p < \infty$) | `Papers/arxiv_2512_07227/UltrafilterSubspace.lean` | `Papers.arxiv_2512_07227.lp.mem_ultrafilterZeroSubmodule_of_finite_support`, `Papers.arxiv_2512_07227.lp.single_mem_ultrafilterZeroSubmodule`, `Papers.arxiv_2512_07227.lp.dense_ultrafilterZeroSubmodule` |
| Remark 3 (principal ultrafilter, closedness, codimension $1$) | `Papers/arxiv_2512_07227/UltrafilterSubspace.lean` | `Papers.arxiv_2512_07227.lp.exists_eq_pure_of_not_isFree`, `Papers.arxiv_2512_07227.lp.ultrafilterZeroSubmodule_pure_eq_ker`, `Papers.arxiv_2512_07227.lp.mem_ultrafilterZeroSubmodule_pure_iff`, `Papers.arxiv_2512_07227.lp.isClosed_ultrafilterZeroSubmodule_of_not_isFree`, `Papers.arxiv_2512_07227.lp.quotientUltrafilterZeroSubmodulePureEquiv`, `Papers.arxiv_2512_07227.lp.rank_quotient_ultrafilterZeroSubmodule_of_not_isFree`, `Papers.arxiv_2512_07227.lp.finrank_quotient_ultrafilterZeroSubmodule_of_not_isFree` |
| Theorem 1 (exponential sequences, continuum codimension, infinite codimension) | `Papers/arxiv_2512_07227/Codimension.lean` | `Papers.arxiv_2512_07227.lp.notMem_ultrafilterZeroSubmodule_of_finite_zeroSet`, `Papers.arxiv_2512_07227.lp.expSeq`, `Papers.arxiv_2512_07227.lp.eventually_ne_zero_linearCombination_expSeq`, `Papers.arxiv_2512_07227.lp.linearCombination_expSeq_notMem_ultrafilterZeroSubmodule`, `Papers.arxiv_2512_07227.lp.linearIndependent_expSeq`, `Papers.arxiv_2512_07227.lp.linearIndependent_mkQ_expSeq`, `Papers.arxiv_2512_07227.lp.continuum_le_rank_quotient_ultrafilterZeroSubmodule_nat`, `Papers.arxiv_2512_07227.lp.aleph0_lt_rank_quotient_ultrafilterZeroSubmodule_nat`, `Papers.arxiv_2512_07227.lp.not_finite_quotient_ultrafilterZeroSubmodule_nat`, `Papers.arxiv_2512_07227.lp.exists_subspace_infinite_codim_disjoint_nat` |
| Remark 2 (arbitrary infinite index types $\alpha$) | `Papers/arxiv_2512_07227/Codimension.lean` | `Papers.arxiv_2512_07227.lp.embedSeq`, `Papers.arxiv_2512_07227.lp.isFree_map_embedding`, `Papers.arxiv_2512_07227.lp.linearIndependent_mkQ_embedSeq_expSeq`, `Papers.arxiv_2512_07227.lp.continuum_le_rank_quotient_ultrafilterZeroSubmodule_of_mem_range`, `Papers.arxiv_2512_07227.lp.continuum_le_rank_quotient_ultrafilterZeroSubmodule_map`, `Papers.arxiv_2512_07227.lp.exists_free_ultrafilter_infinite_codim_disjoint`, `Papers.arxiv_2512_07227.lp.exists_subspace_infinite_codim_disjoint` |
| Theorem 2 (unbounded disjointly almost trivial functionals) | `Papers/arxiv_2512_07227/UnboundedFunctional.lean` | `Papers.arxiv_2512_07227.exists_unbounded_linearMap_ker_le_of_not_finite`, `Papers.arxiv_2512_07227.lp.exists_disjointly_almost_trivial_unbounded_functional_nat`, `Papers.arxiv_2512_07227.lp.exists_disjointly_almost_trivial_unbounded_functional`, `Papers.arxiv_2512_07227.lp.exists_disjointly_almost_trivial_unbounded_functional_indexed` |
| Remark 4 ($p < \infty$ discontinuity vs. $l_\infty$ ultralimit) | `Papers/arxiv_2512_07227/UnboundedFunctional.lean` | `Papers.arxiv_2512_07227.lp.not_continuous_of_ultrafilterZeroSubmodule_le_ker`, `Papers.arxiv_2512_07227.lp.unbounded_of_ultrafilterZeroSubmodule_le_ker`, `Papers.arxiv_2512_07227.lp.ultralimitCLM_ne_zero`, `Papers.arxiv_2512_07227.lp.ultrafilterZeroSubmodule_le_ker_ultralimitCLM`, `Papers.arxiv_2512_07227.lp.exists_nontrivial_continuous_ultralimit_vanishing_on_subspace` |

## Verification

- Build: `lake build`
- Lint & axiom audit: `lake exe runLinter --no-build`
- Module system: `lake env .lake/build/bin/module-system 'Papers.arxiv_2512_07227'`
