# Formalization of `arxiv-2502.21272`: *$B_h$-sets of real and complex numbers*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Melvyn B. Nathanson
- **Publication**: *Canadian Mathematical Bulletin* **69** (2026), 137–141 (`arXiv:2502.21272`)
- **Lean Umbrella**: `Papers.arxiv_2502_21272` (`Papers/arxiv-2502.21272.lean`)

## Source & Attribution

- **Title**: *$B_h$-sets of real and complex numbers*
- **Author(s)**: Melvyn B. Nathanson
- **Source**: [https://arxiv.org/abs/2502.21272](https://arxiv.org/abs/2502.21272) (latest arXiv record: [`arXiv:2502.21272v3`](https://arxiv.org/abs/2502.21272v3), 2025-03-05); DOI: [10.4153/S0008439525100775](https://doi.org/10.4153/S0008439525100775); Journal reference: Canadian Mathematical Bulletin 69 (2026), 137-141
- **Copyright**: Copyright © 2025 Melvyn B. Nathanson (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2502.21272.lean` and `Papers/arxiv-2502.21272/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Mathematical Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Canonical Carriers & Layer Reuse

- **Scalar field $K = \mathbb{R}$ or $\mathbb{C}$ and $K^n$ with $\|\cdot\|_\infty$**: Modeled via Mathlib's `(K : Type*) [RCLike K]` and `Fin n → K`, whose canonical `NormedAddCommGroup` and `CompleteSpace` instances equip `Fin n → K` with the $\ell^\infty$ supremum norm and Baire space structure (`Mathlib.Topology.Baire.CompleteMetrizable`).
- **Sumsets and higher Sidon sets**: Reuses Mathlib's pointwise sumset `h • A` (`Mathlib.Algebra.Group.Pointwise.Set.Basic`) and Layer 3's `Set.IsAddSidon` (`PaperLib.Combinatorics.Additive.Sidon`) and `Set.IsAddSidonOfOrder` (`PaperLib.Combinatorics.Additive.HigherSidon`, including `Set.isAddSidonOfOrder_two_one_iff_isAddSidon` and `Set.IsAddSidonOfOrder.mono_bound`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1, $h$-fold sumset $hA$ (lines 198–204) | `Defs.lean` | `Set.nsmul_eq_setOf_sum` |
| Section 1, integer simplex $\mathcal{X}_{h,n}$ (lines 205–208) | `Defs.lean` | `Finset.natSimplex`, `Set.natSimplex`, `Finset.coe_natSimplex`, `Set.finite_natSimplex` |
| Section 1, Eq. (1) (sup-norm bound $\|\mathbf{x}-\mathbf{y}\|_\infty \le h$, lines 209–214) | `Defs.lean` | `Set.abs_sub_le_of_mem_natSimplex`, `Set.norm_sub_le_of_mem_natSimplex`, `Set.norm_sub_eq_sup'_abs_sub`, `Set.sup'_abs_sub_le_of_mem_natSimplex`, `Set.sum_abs_sub_le_two_mul_of_mem_natSimplex` |
| Section 1, dot product & $hA = \{\mathbf{x}\cdot\mathbf{a} : \mathbf{x} \in \mathcal{X}_{h,n}\}$ (lines 216–228) | `Defs.lean` | `Set.nsmul_range_eq_image_natSimplex`, `sum_nsmul_eq_dotProduct` |
| Section 1, $B_h$-vectors, $\mathcal{B}_h$, and permutation invariance (lines 230–245) | `Defs.lean` | `IsBhVector`, `bhVectorSet`, `isBhVector_iff_ncard_eq`, `isBhVector_two_iff_isAddSidon`, `isBhVector_iff_injOn_natSimplex`, `IsBhVector.comp_equiv`, `mem_bhVectorSet_comp_perm_iff` |
| Section 2, Theorem 1 (openness of $\mathcal{B}_h$, lines 254–297) | `OpenDense.lean` | `isOpen_bhVectorSet`, `mem_bhVectorSet_add_of_norm_lt`, `norm_sum_nsmul_sub_le_two_mul_norm` |
| Section 2, Lemma 1 (arbitrarily small $B_h$-vectors & contraction, lines 306–323) | `Defs.lean`, `OpenDense.lean` | `exists_mem_bhVectorSet_norm_lt`, `isBhVector_smul_iff`, `baseBhVector`, `isBhVector_baseBhVector` |
| Section 2, Theorem 2 (density of $\mathcal{B}_h$, lines 326–403) | `OpenDense.lean` | `dense_bhVectorSet`, `exists_mem_bhVectorSet_norm_sub_lt` |
| Section 2, Theorem 3 (dense open $\mathcal{B}_h$, lines 408–411) | `OpenDense.lean` | `dense_and_isOpen_bhVectorSet` |
| Section 2, Theorem 4 (Baire density of $\mathcal{B}_\infty = \bigcap_{h=1}^\infty \mathcal{B}_h$, lines 416–427) | `Defs.lean`, `OpenDense.lean` | `bhInfVectorSet`, `dense_bhInfVectorSet` |
| Section 3, $B_h[g]$-vectors, monotonicity, and density (lines 433–447) | `Defs.lean`, `OpenDense.lean` | `IsBhgVector`, `bhgVectorSet`, `IsBhgVector.mono_bound`, `IsBhVector.isBhgVector`, `bhVectorSet_subset_bhgVectorSet`, `dense_bhgVectorSet`, `not_dense_bhgVectorSet_zero` |
| Section 3, closing `Problem` on openness of $B_h[g]$-vectors (lines 451–453) | `Defs.lean`, `OpenDense.lean` | `isBhgVector_iff_forall_powersetCard`, `isOpen_bhgVectorSet`, `dense_and_isOpen_bhgVectorSet` |
| Concrete $\mathbb{R}^3$ and $\mathbb{C}^3$ non-vacuity & benchmark witnesses | `Defs.lean`, `OpenDense.lean` | `complex_witness_mem_bhInfVectorSet`, `real_ap_notMem_bhVectorSet`, `complex_ap_notMem_bhVectorSet`, `real_ap_mem_bhgVectorSet`, `exists_ball_subset_bhVectorSet_complex`, `exists_mem_bhInfVectorSet_complex_approx_ap`, `exists_mem_bhInfVectorSet_real_approx_ap` |

## Mathematical Notes

1. **Quantitative perturbation radius**: Every theorem and lemma statement in the source holds unconditionally for all $n, h \in \mathbb{N}$ (and $1 \le g$ for $B_h[g]$ density); hence there are no statement-level formalization divergences. Inside the proofs of Theorems 1 and 2 (lines 269, 291, 361, 367), the paper bounds $|(\mathbf{y} - \mathbf{x}) \cdot \mathbf{b}|$ by $\|\mathbf{y} - \mathbf{x}\|_\infty \|\mathbf{b}\|_\infty \le h \|\mathbf{b}\|_\infty$; the exact $\ell^1$–$\ell^\infty$ Hölder bound uses $\sum_{i=1}^n |x_i - y_i| \le 2h$ (`Set.sum_abs_sub_le_two_mul_of_mem_natSimplex`, commented out on line 214 of `main.tex`), yielding the perturbation radius $\Delta / (2h)$ formalized in `norm_sum_nsmul_sub_le_two_mul_norm` and `mem_bhVectorSet_add_of_norm_lt`.
2. **Affirmative resolution of the closing Problem**: Section 3 concludes with the question of whether the set of $B_h[g]$-vectors is also open in $K^n$. Using the bijection `natSimplexEquivSym` between $\mathcal{X}_{h,n}$ and $h$-element multisets supported on `Set.range a`, `isBhgVector_iff_forall_powersetCard` expresses `bhgVectorSet K n h g` as the intersection of the open configuration space of injective $n$-tuples with the complements of finitely many closed linear subspaces indexed by $(g + 1)$-element subsets of $\mathcal{X}_{h,n}$, proving `isOpen_bhgVectorSet` for all $n, h, g \in \mathbb{N}$.
