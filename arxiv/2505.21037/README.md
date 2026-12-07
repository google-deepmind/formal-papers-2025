# Factorization of Positive Definite Kernels: $C^*$-Algebraic, Operator-Valued, and Scalar Contexts (`arXiv:2505.21037`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies between the compiled LaTeX statements in Jorgensen and Tian, *"Factorization of positive definite kernels. Correspondences: $C^{*}$-algebraic and operator valued context vs scalar valued kernels"* (`arXiv:2505.21037`, `gpd.tex`) and the mathematically true statements verified in Lean 4. Every entry below is backed by a compiling counterexample on genuine $C^*$-algebraic carriers satisfying all standing assumptions of the paper, together with the corresponding amended theorem.

---

### 1. Corollary 6, item (2): Scalar multiple bound $\lambda \in [0, 1]$ (`gpd.tex`, Section 3, lines 383–384)

- **Compiled statement**: Item (2) of Corollary 6 states:
  > "$K \le L \iff K = \lambda L$ for some constant $\lambda \in \mathbb{C}$."
- **Note**: The reverse implication fails whenever $\lambda \notin [0, 1]$ (for instance, for $\lambda = 2$, $K = 2L$ belongs to $\mathcal{M}$ and satisfies $K = \lambda L$, yet $L - K = -L$ is not generalized positive definite when $L \neq 0$, so $K \not\le L$). Because Theorem 4 requires $0 \le A \le I_{H_{\tilde{L}}}$, a scalar Radon--Nikodym derivative $A = \lambda I_{H_{\tilde{L}}}$ corresponds to a dominated kernel $K \le L$ if and only if $\lambda \in [0, 1]$.
- **Compiling counterexample**: `Papers.arxiv_2505_21037.counterexample_cor6_unbounded_scalar` in `Papers/arxiv_2505_21037/QuantumSimulation.lean`, using `idMatrixKernel` over $\mathfrak{A} = B(\mathbb{C}^2)$ with $X = \mathrm{Fin}\,2$ and $H = \mathbb{C}^2$: $L \neq 0$ has irreducible representation $\pi_L$, $K = 2 \bullet L$ satisfies $K(s,t)(a) = 2 \cdot L(s,t)(a)$, and $K \not\le L$.
- **Formalized statement**: Item (2) is sharpened to
  $$\forall K \in \mathcal{M},\quad K \le L \iff \exists c \in [0, 1],\ K = c \cdot L,$$
  proved in `Papers.arxiv_2505_21037.KernelSet.irreducible_rep_tfae` and `Papers.arxiv_2505_21037.irreducible_of_minimal_tfae`.

---

### 2. Corollary 6: Nonzero kernel hypothesis $L \neq 0$ (`gpd.tex`, Section 3, lines 379–387)

- **Compiled statement**: Corollary 6 states the equivalence of (1) $\pi_L$ is irreducible, (2) dominated kernels $K \le L$ are scalar multiples of $L$, and (3) $dK/dL = \lambda I_{H_{\tilde{L}}}$, without assuming $L \neq 0$.
- **Note**: For the zero kernel $L = 0 \in \mathcal{M}$, the canonical RKHS $H_{\tilde{L}}$ is zero-dimensional, so $\pi_L = 0$ is not irreducible (an irreducible representation is required to be nonzero, i.e., $H_{\tilde{L}} \neq \{0\}$). Meanwhile, every $K \le 0$ satisfies $K = 0 = 0 \cdot L$ and $dK/dL = 0 = 0 \cdot I_{H_{\tilde{L}}}$, so both (2) and (3) hold vacuously even in the sharpened form $\lambda \in [0, 1]$.
- **Compiling counterexample**: `Papers.arxiv_2505_21037.counterexample_cor6_zero_kernel` in `Papers/arxiv_2505_21037/QuantumSimulation.lean` shows for $L = 0$ on $\mathfrak{A} = B(\mathbb{C}^2)$, $X = \mathrm{Fin}\,2$, $H = \mathbb{C}^2$ that both (2) (with $c \in [0, 1]$) and (3) hold, whereas $\pi_L$ is not irreducible.
- **Formalized statement**: Adding the nonzero-kernel hypothesis $L \neq 0$ restores the full equivalence in `Papers.arxiv_2505_21037.KernelSet.irreducible_rep_tfae` and `Papers.arxiv_2505_21037.irreducible_of_minimal_tfae`.

---

### 3. Corollary 8: Codomain of the effect map $\Phi(T) = A^{1/2} T A^{1/2}$ (`gpd.tex`, Section 3, lines 442–456)

- **Compiled statement**: Corollary 8 states that for minimal factorizations of $K \le L$ with $0 \le A \le I$ in $\pi_L(\mathfrak{A})'$, there exists a completely positive trace-nonincreasing map
  $$\Phi : \pi_L(\mathfrak{A}) \to \pi_L(\mathfrak{A}), \qquad \Phi(T) = A^{1/2} T A^{1/2},$$
  satisfying $K(s, t)(a) = V_L(s)^* \Phi(\pi_L(a)) V_L(t)$.
- **Note**: Since $\pi_L$ is unital, $\Phi(\pi_L(1)) = A^{1/2} I A^{1/2} = A$. Hence $\Phi$ maps $\pi_L(\mathfrak{A})$ into $\pi_L(\mathfrak{A})$ if and only if $A \in \pi_L(\mathfrak{A})$ (proved in `Papers.arxiv_2505_21037.quantumEffectCP_mapsTo_range_iff`). While this holds automatically when $\pi_L$ is irreducible (Remark 9; `quantumEffectCP_mapsTo_range_of_isIrreducible`), it fails in general for reducible minimal realizations where $\pi_L(\mathfrak{A})' \not\subseteq \pi_L(\mathfrak{A})$.
- **Compiling counterexample**: `Papers.arxiv_2505_21037.counterexample_cor8_codomain_not_in_range` in `Papers/arxiv_2505_21037/QuantumSimulation.lean` constructs minimal realizations over $\mathfrak{A} = B(\mathbb{C}^2)$ on $H = \mathbb{C}^2 \oplus \mathbb{C}^2$ with $\pi_L(a) = a \oplus a$, $V_L = \mathrm{id}$, $V_K = \mathrm{pr}_1$, $\pi_K = \mathrm{id}$, and $A = I \oplus 0 \in \pi_L(\mathfrak{A})'$. Here $K \le L$, $0 \le A \le I$, and $\Phi(\pi_L(1)) = A \notin \pi_L(\mathfrak{A})$.
- **Formalized statement**: Taking the ambient operator algebra $B(\mathscr{L}_L)$ as codomain of $\Phi(T) = A^{1/2} T A^{1/2}$ (with its completely positive map structure on $B(\mathscr{L}_L)$ and predual trace-nonincreasing completely positive action on trace-class operators $\mathcal{S}_1(\mathscr{L}_L)$) yields the true simulation theorem in `Papers.arxiv_2505_21037.KernelSet.quantum_channel_simulation` and `Papers.arxiv_2505_21037.quantum_channel_simulation`.

## Source & Attribution

- **Title**: *Factorization of positive definite kernels. Correspondences: $C^{*}$-algebraic and operator valued context vs scalar valued kernels*
- **Author(s)**: Palle E. T. Jorgensen, James Tian
- **Copyright**: Copyright © 2025 Palle E. T. Jorgensen, James Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21037 (`arXiv:2505.21037v1`); arXiv math.OA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the results of Jorgensen and Tian (`arXiv:2505.21037`, `gpd.tex`), developing a Stinespring-type factorization and domination theory for generalized positive definite kernels $K : X \times X \to L(\mathfrak{A}, L(H))$ taking values in bounded linear maps from a unital $C^*$-algebra $\mathfrak{A}$ (or group $\ast$-algebra $\mathbb{C}[G]$) into bounded operators on a complex Hilbert space $H$.

Every theorem, proposition, corollary, remark formalization, and counterexample is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, inside `namespace Papers.arxiv_2505_21037`. Three minor discrepancies in the compiled statements of Corollary 6 and Corollary 8 are documented with compiling counterexamples on $B(\mathbb{C}^2)$ and sharp amended theorems in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2505_21037.lean`: Umbrella module re-exporting the four leaf modules below.
- `Papers/arxiv_2505_21037/Basic.lean`:
  - Generalized positive definiteness (`IsGeneralizedPD`) and Hilbert-admissibility (`IsAdmissibleKernel`).
  - Associated scalar-valued kernel (`scalarKernel`), Hermitian and positive-semidefiniteness properties, and canonical scalar reproducing kernel Hilbert space (`KernelRKHS`, `kernelFeature`) built via `Matrix.PosSemidef.KolmogorovSpace`.
  - Canonical bounded operators $V(t) : H \to H_{\tilde{K}}$ (`kernelFactorV`) and $\ast$-representation $\pi : \mathfrak{A} \to B(H_{\tilde{K}})$ (`kernelRep`) satisfying $K(s, t)(a) = V(s)^* \pi(a) V(t)$.
  - Automatic admissibility (`isAdmissibleKernel_of_cstarAlgebra`) and norm continuity (`norm_apply_le_of_isGeneralizedPD`) over unital $C^*$-algebras, plus the cone $\mathcal{M}$ (`KernelSet`) with `AddCommMonoid` and `Module ℝ≥0` structure.
- `Papers/arxiv_2505_21037/Factorization.lean`:
  - Stinespring-type factorization equivalences (`factorization_iff_isGeneralizedPD` for unital $C^*$-algebras and `factorization_iff_isGeneralizedPD_and_isAdmissible` for admissible $\ast$-algebras).
  - Minimality (`IsMinimalFactorization`) and existence/uniqueness of intertwining unitary equivalences between minimal realizations (`minimalEquiv`, `existsUnique_minimal_equiv`, `existsUnique_minimal_equiv_between`).
  - Group-algebra $\mathbb{C}[G]$ specialization (Remark 10): `IsGroupGeneralizedPD`, `groupLinearKernel`, automatic admissibility (`isAdmissibleKernel_groupLinearKernel`), unitary representation factorization (`group_factorization_iff_isGroupGeneralizedPD`), and uniqueness of minimal unitary realizations (`existsUnique_minimal_group_equiv_between`).
  - Concrete noncommutative $B(\mathbb{C}^2)$ and nonabelian $S_3$ witnesses (`exists_nontrivial_kernelSet_witness`, `exists_nontrivial_nonabelian_groupKernel_witness`, and sign-negation refutations).
- `Papers/arxiv_2505_21037/Domination.lean`:
  - Domination partial order $K \le L$ on `KernelSet` (`KernelSet.instPartialOrder`, `KernelSet.instOrderBot`, `KernelSet.instIsOrderedAddMonoid`, `KernelSet.instPosSMulMono`) and scalar-kernel characterization (`KernelSet.le_iff_posSemidef_scalarKernel_sub`).
  - Contractive RKHS domination intertwiner (`KernelSet.dominationIntertwiner`) and commutant characterization (`KernelSet.le_iff_exists_commutant_op`, `KernelSet.existsUnique_commutant_op_of_le`).
  - Operator-valued Radon--Nikodym derivative $dK/dL = A \in \pi_L(\mathfrak{A})'$ (`KernelSet.radonNikodymDeriv`) with positivity, contractivity, uniqueness, monotonicity, scaling, and additivity properties.
- `Papers/arxiv_2505_21037/QuantumSimulation.lean`:
  - Transport of irreducibility and domination along `minimalEquiv` to arbitrary minimal realizations (`isIrreducible_iff_of_minimal`, `le_iff_exists_commutant_op_of_minimal`, `existsUnique_commutant_op_of_minimal`).
  - Sharp repaired irreducibility equivalence (`KernelSet.irreducible_rep_tfae`, `irreducible_of_minimal_tfae`) and compiling $B(\mathbb{C}^2)$ counterexamples for unbounded scalars and the zero kernel (`counterexample_cor6_unbounded_scalar`, `counterexample_cor6_zero_kernel`).
  - Generalized states $\Phi_K(a)(s, t) = K(s, t)(a)$ and their positive-definiteness on positive $C^*$-algebra elements (`KernelSet.generalizedState`, `KernelSet.posSemidef_generalizedState_of_nonneg`, `KernelSet.matrixPosSemidef_generalizedState_of_nonneg`).
  - Quantum channel simulation (`quantumEffectCP`, `quantumEffectTraceClass`, `operatorTrace_quantumEffectCP_le`, `isTraceClassCP_quantumEffectTraceClass`, `traceClassTraceCLM_quantumEffectTraceClass_le`, `KernelSet.quantum_channel_simulation`, `quantum_channel_simulation`) via completely positive trace-nonincreasing effect maps $\Phi(T) = A^{1/2} T A^{1/2}$.
  - Exact range-preservation criterion (`quantumEffectCP_mapsTo_range_iff`), irreducible range preservation (`quantumEffectCP_mapsTo_range_of_isIrreducible`), reducible codomain counterexample (`counterexample_cor8_codomain_not_in_range`), and joint non-scalar witness on $B(\mathbb{C}^2)$ (`exists_nontrivial_nonscalar_domination_witness`).

## Source Correspondence

| Compiled source (`gpd.tex`) | Formalized Lean declarations |
|:--- |:--- |
| Section 2, Definition 1 (`\label{def:1}`, `\eqref{eq:a1}`) | `IsGeneralizedPD`, `IsAdmissibleKernel`, `KernelSet`, `isAdmissibleKernel_of_cstarAlgebra`, `norm_apply_le_of_isGeneralizedPD` |
| Section 2, Scalar RKHS (`\eqref{eq:2}`, `\eqref{eq:a3}`, `\eqref{eq:a4}`, `\eqref{eq:4}`, `\eqref{eq:5}`) | `scalarKernel`, `posSemidef_scalarKernel`, `KernelRKHS`, `kernelFeature`, `kernelFeature_dense`, `kernelFactorV`, `kernelRep`, `kernelFactorV_adjoint_comp_kernelRep_comp_kernelFactorV` |
| Section 2, Theorem 2 (factorization & minimal uniqueness) | `factorization_iff_isGeneralizedPD`, `factorization_iff_isGeneralizedPD_and_isAdmissible`, `IsMinimalFactorization`, `minimalEquiv`, `existsUnique_minimal_equiv`, `existsUnique_minimal_equiv_between` |
| Section 3, Definition 3 (domination order) | `KernelSet.instPartialOrder`, `KernelSet.le_iff`, `KernelSet.le_iff_exists_add`, `KernelSet.le_iff_posSemidef_scalarKernel_sub` |
| Section 3, Theorem 4 (`\label{thm:4}`, `\eqref{eq:7}`) | `KernelSet.dominationIntertwiner`, `KernelSet.le_iff_exists_commutant_op`, `KernelSet.existsUnique_commutant_op_of_le`, `le_iff_exists_commutant_op_of_minimal`, `existsUnique_commutant_op_of_minimal` |
| Section 3, Definition 5 (Radon--Nikodym derivative) | `KernelSet.radonNikodymDeriv`, `KernelSet.eq_radonNikodymDeriv_iff`, `KernelSet.radonNikodymDeriv_nonneg`, `KernelSet.radonNikodymDeriv_le_one`, `KernelSet.radonNikodymDeriv_mem_commutant` |
| Section 3, Corollary 6 (irreducibility vs. scalar domination; see `## Formalization Notes`) | `KernelSet.irreducible_rep_tfae`, `irreducible_of_minimal_tfae`, `counterexample_cor6_unbounded_scalar`, `counterexample_cor6_zero_kernel` |
| Section 3, Remark 7 (generalized states) | `KernelSet.generalizedState`, `KernelSet.posSemidef_generalizedState_of_nonneg`, `KernelSet.matrixPosSemidef_generalizedState_of_nonneg` |
| Section 3, Corollary 8 & Remark 9 (quantum channel simulation; see `## Formalization Notes`) | `quantumEffectCP`, `quantumEffectTraceClass`, `KernelSet.quantum_channel_simulation`, `quantum_channel_simulation`, `quantumEffectCP_mapsTo_range_iff`, `quantumEffectCP_mapsTo_range_of_isIrreducible`, `counterexample_cor8_codomain_not_in_range` |
| Section 3, Remark 10 (group-algebra $\mathbb{C}[G]$ kernels) | `IsGroupGeneralizedPD`, `groupLinearKernel`, `isGeneralizedPD_groupLinearKernel_iff`, `isAdmissibleKernel_groupLinearKernel`, `groupKernelRep`, `group_factorization_iff_isGroupGeneralizedPD`, `IsMinimalGroupFactorization`, `existsUnique_minimal_group_equiv_between` |

## Scope and Assumptions

- All results are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no extra axioms, and no conjectural hypotheses.
- Historical remarks, bibliographic pointers, and informal quantum-information analogies in Remarks 7 and 9 (such as Choquet-boundary analogies and literature citations) are prose context rather than formal mathematical statements; all formal mathematical content in Remarks 7, 9, and 10 is formalized.
- Uncompiled auxiliary files in the source archive (such as `pgflibraryarrows.meta.code.tex`) are excluded.
