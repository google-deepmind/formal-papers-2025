# Generalized Discrete Orlicz-Morrey Spaces (`arXiv:2511.04004`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hukmashabiyya Ariq Gumilar, Al Azhary Masta, and Siti Fatimah, *Generalized Discrete Orlicz-Morrey Spaces* (`arXiv:2511.04004`, dated 2025-11-06). Every definition, lemma, theorem, and explicit sequence example in the paper is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Subsection 3.3, display calculation for $x = y$ (`arXiv:2511.04004`, `Template.tex`, lines 249–256)**:
   - **Note**: For $s = p = \frac{1}{2}$, $\Phi_s(t) = t^{1/2}$, $\phi(2N + 1) = 2N + 1$, and $x = y = \bigl((1 + \sqrt{2})^{-2(|k|+1)}\bigr)_{k \in \mathbb{Z}}$, the text evaluates $\|x\|_{\ell_{\phi, \Phi_s}} = \|y\|_{\ell_{\phi, \Phi_s}} = 1$ accurately via Subsection 3.2, and then writes $x + y = \bigl(2(1 + \sqrt{2})^{-2(|k|+1)}\bigr)_{k \in \mathbb{Z}}$ and asserts $\|x + y\|_{\ell_{\phi, \Phi_s}} = 4 > 1 + 1 = \|x\|_{\ell_{\phi, \Phi_s}} + \|y\|_{\ell_{\phi, \Phi_s}}$. Because $y = x$, we have $x + y = 2x$, so by positive homogeneity $\|x + y\|_{\ell_{\phi, \Phi_s}} = 2\|x\|_{\ell_{\phi, \Phi_s}} = 2 = \|x\|_{\ell_{\phi, \Phi_s}} + \|y\|_{\ell_{\phi, \Phi_s}}$ (in the first displayed line of the proof, $\bigl|2(1 + \sqrt{2})^{-2(|k|+1)}\bigr|^{1/2}$ was expanded with $2^2$ inside the $1/2$-power rather than $2^1$).
   - **Formalized Resolution**:
     - `Papers.arxiv_2511_04004.discreteOrliczMorreyNorm_example_half_self_add` proves $\|x\|_{\ell_{\phi, \Phi_s}} = 1$ and $\|x + x\|_{\ell_{\phi, \Phi_s}} = 2$ for $x_k = (1 + \sqrt{2})^{-2(|k|+1)}$.
     - `Papers.arxiv_2511_04004.not_norm_triangle_discreteOrliczMorreyNorm` confirms the paper's intended conclusion that $\|\cdot\|_{\ell_{\phi, \Phi_s}}$ is not a norm for $s = p = \frac{1}{2}$ and $\phi(2N + 1) = 2N + 1$ by taking the disjointly supported unit sequences $u = \delta_0$ and $v = \delta_1$, for which $\|u\|_{\ell_{\phi, \Phi_s}} = \|v\|_{\ell_{\phi, \Phi_s}} = 1$ and $\|u + v\|_{\ell_{\phi, \Phi_s}} = 4 > 2 = \|u\|_{\ell_{\phi, \Phi_s}} + \|v\|_{\ell_{\phi, \Phi_s}}$.

## Source & Attribution

- **Title**: *Generalized Discrete Orlicz-Morrey Spaces*
- **Author(s)**: Hukmashabiyya Ariq Gumilar, Al Azhary Masta, Siti Fatimah
- **Copyright**: Copyright © 2025 Hukmashabiyya Ariq Gumilar, Al Azhary Masta, Siti Fatimah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.04004 (`arXiv:2511.04004v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

For $s \in (0, 1]$, an $s$-Young function $\Phi_s : [0, \infty) \to [0, \infty)$, and a positive Morrey weight $\phi : \mathbb{N} \to (0, \infty)$ evaluated on interval cardinalities $|S_{m,N}| = 2N + 1$ over symmetric integer intervals $S_{m,N} = \{m - N, \dots, m + N\} \subset \mathbb{Z}$, the generalized discrete Orlicz-Morrey space $\ell_{\phi, \Phi_s}$ consists of sequences $x : \mathbb{Z} \to \mathbb{R}$ with finite Luxemburg-type functional

$$\|x\|_{\ell_{\phi, \Phi_s}} = \sup_{m \in \mathbb{Z},\, N \in \mathbb{N}_0} \inf \left\{ b > 0 \;\middle|\; \frac{\phi(2N + 1)}{|S_{m,N}|} \sum_{k \in S_{m,N}} \Phi_s\!\left(\frac{|x_k|}{b}\right) \le 1 \right\}.$$

The formalization covers all sections of `arXiv:2511.04004` (2025-11-06) under standard Lean axioms:

- **Section 2 (Preliminaries)**: $s$-convexity on $[0, \infty)$, the implication from convexity at $0$ to $s$-convexity for all $s \in (0, 1]$, Young functions (bridged to `MusielakOrliczSeq.OrliczFun`), $s$-Young functions, growth/monotonicity properties, right-continuous generalized inverses $\Phi_s^{-1}$, and classical $s = 1$ modular-to-norm lemmas.
- **Section 3 (Main Results & Examples)**:
  - **Subsection 3.1**: Definition of $\ell_{\phi, \Phi_s}$ (`DiscreteOrliczMorreySpace`), modular-to-norm equivalences (Lemmas 3.2–3.6), and the quasi-norm triangle inequality $\|x + y\|_{\ell_{\phi, \Phi_s}} \le 2^{1/s}\bigl(\|x\|_{\ell_{\phi, \Phi_s}} + \|y\|_{\ell_{\phi, \Phi_s}}\bigr)$ (Theorem 3.7, packaged via `NormedSpace.IsQuasiNorm`).
  - **Subsection 3.2**: Exact local and global Luxemburg norm evaluations for the geometric-decay sequences $x_k = D^{-(|k|+1)/p}$ ($D > 1$, $p > 0$) with $\phi(2N+1) = 2N+1$ and $\Phi_s(t) = t^p$.
  - **Subsection 3.3**: Proof that $\|\cdot\|_{\ell_{\phi, \Phi_s}}$ fails the ordinary triangle inequality for $s = p = 1/2$ via disjointly supported unit impulses (`not_norm_triangle_discreteOrliczMorreyNorm`), clarification of the proportional sequence $x = y$ in the paper's display calculation (`discreteOrliczMorreyNorm_example_half_self_add`; see `## Formalization Notes`), sequential quasi-completeness of $\ell_{\phi, \Phi_s}$ (Theorem 3.8, via `NormedSpace.IsQuasiComplete`), and reduction to a Banach space when $s = 1$.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2511_04004` and are re-exported by [`Papers/arxiv_2511_04004.lean`](Papers/arxiv_2511_04004/).

| File | Source Sections | Key Formalized Declarations |
|:--- |:--- |:--- |
| [`YoungFunction.lean`](Papers/arxiv_2511_04004/YoungFunction.lean) | Section 2 (Defs 2.2–2.7, Lemmas 2.3–2.8) | `IsSConvexOn`, `isSConvexOn_of_convexOn`, `IsYoungFunction`, `isYoungFunction_iff_isOrliczFunction`, `IsSYoungFunction`, `IsSYoungFunction.map_mul_le`, `IsSYoungFunction.monotoneOn_div_rpow`, `IsSYoungFunction.strictMonoOn`, `sYoungInv`, `IsSYoungFunction.sYoungInv_zero`, `IsSYoungFunction.monotoneOn_sYoungInv`, `IsSYoungFunction.apply_sYoungInv` |
| [`OrliczMorreySpace.lean`](Papers/arxiv_2511_04004/OrliczMorreySpace.lean) | Sections 2–3 (Defs 2.9–3.1, Lemmas 2.10–2.13, Lemmas 3.2–3.6, Theorem 3.7) | `IsMorreyWeight`, `not_isMorreyWeight_zero`, `not_isMorreyWeight_sq`, `localOrliczMorreySum`, `localOrliczMorreyNorm`, `discreteOrliczMorreyENorm`, `MemDiscreteOrliczMorrey`, `discreteOrliczMorreyNorm`, `localOrliczMorreySum_div_norm_le_one`, `localOrliczMorreyNorm_le_one_iff`, `forall_localOrliczMorreySum_le_one_iff_norm_eq_zero`, `forall_localOrliczMorreySum_le_rpow_iff_norm_le_one`, `localOrliczMorreySum_mul_eq_zero_iff_norm_eq_zero`, `DiscreteOrliczMorreySpace`, `DiscreteOrliczMorreySpace.isQuasiNorm` |
| [`QuasiBanachAndExamples.lean`](Papers/arxiv_2511_04004/QuasiBanachAndExamples.lean) | Section 3 (Subsections 3.2–3.3, Theorem 3.8) | `abs_apply_le_sYoungInv_mul_norm`, `isQuasiComplete_discreteOrliczMorreySpace`, `isQuasiBanach_discreteOrliczMorreySpace`, `exampleSeq`, `sum_symmInterval_zero_rpow_neg`, `localOrliczMorreyNorm_zero_exampleSeq`, `discreteOrliczMorreyNorm_exampleSeq`, `memDiscreteOrliczMorrey_exampleSeq`, `not_memDiscreteOrliczMorrey_const_one_half`, `discreteOrliczMorreyNorm_example_half_self_add`, `not_norm_triangle_discreteOrliczMorreyNorm`, `not_isQuasiNorm_one_discreteOrliczMorreySpace_half`, `witness_quasiBanach_nonNormable_half`, `discreteOrliczMorreyNorm_add_le_of_isYoungFunction`, `isNorm_discreteOrliczMorreySpace_one`, `isBanach_discreteOrliczMorreySpace_one`, `witness_banach_classical_sq` |
