# Formalization of *A New $q$-Heisenberg Algebra* (`arXiv:2506.04248v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies between summary formulas and derived proofs/definitions appear in the compiled LaTeX source `a-new-q-Heisenberg-algebra.tex` (`arXiv:2506.04248v1`):

1. **Proof of Proposition 1.4 (`a-new-q-Heisenberg-algebra.tex` line 242)**:
   - *Source discrepancy*: Line 242 writes $\delta_{\hat{x}}(\hat{p}) = i\hbar q^{-1/2}\hbar\hat{\Lambda}$ with a duplicated factor of $\hbar$; matching the defining relation (4) and Remark 2.3 requires $\delta_{\hat{x}}(\hat{p}) = i\hbar q^{-1/2}\hat{\Lambda}$.
   - *Formalization & counterexample*: `Papers.arxiv_2506_04248.wessDeltaX` and `WessOreExtension.qHalf_xp_sub` formalize the iterated Ore extension with $\delta_{\hat{x}}(\hat{p}) = i\hbar q^{-1/2}\hat{\Lambda}$, and `Papers.arxiv_2506_04248.WessOreExtension.counterexample_prop1_4_dup_hbar` shows at $q = 4, q^{1/2} = 2, \hbar = 2$ ($\hbar^2 = 4$) that the duplicated-$\hbar$ formula violates (4).

2. **Proposition 1.6 (`Schmudgen1999`, `a-new-q-Heisenberg-algebra.tex` lines 270–271 vs. lines 293, 313)**:
   - *Source discrepancy*: The statement of Proposition 1.6 writes
     $$\hat{p}\hat{x} = i q^{1/2}\hat{u} - i q^{-1/2}\hat{u}^{-1}\hbar, \qquad \hat{x}\hat{p} = i q^{-1/2}\hat{u}^{-1} - i q^{1/2}\hat{u}\hbar,$$
     omitting the factor $\hbar$ on the first term of each right-hand side and reversing the sign and exponent of the first term in $\hat{p}\hat{x}$. The proof immediately following (lines 293 and 313) derives the intended Schmüdgen relations
     $$\hat{p}\hat{x} = -i q^{-1/2}\hat{u}\hbar + i q^{1/2}\hat{u}^{-1}\hbar, \qquad \hat{x}\hat{p} = -i q^{1/2}\hat{u}\hbar + i q^{-1/2}\hat{u}^{-1}\hbar.$$
   - *Formalization & counterexample*: `Papers.arxiv_2506_04248.SchmudgenAlgebra.schmudgen_equiv_relations` proves the bidirectional equivalence for $q^2 \neq 1$ using the derived formulas from lines 293 and 313, and `Papers.arxiv_2506_04248.SchmudgenAlgebra.counterexample_prop1_6_statement` verifies directly in `SchmudgenAlgebra 4 2 2` ($q = 4, q^{1/2} = 2, \hbar = 2$) that the stated formulas (13)–(14) disagree with the defining relations (11)–(12).

3. **Vector space basis in Remark 1.7 (`a-new-q-Heisenberg-algebra.tex` line 318)**:
   - *Source discrepancy*: Line 318 states the basis of $\mathcal{H}^{SCH}$ as $\{\hat{p}^r\hat{u}^n, \hat{x}^s\hat{u}^n \mid r, s, n \in \mathbb{N}\}$, restricting the exponent $n$ to $\mathbb{N}$ rather than $\mathbb{Z}$ and omitting $\hat{u}^{-1}$.
   - *Formalization & counterexample*: `Papers.arxiv_2506_04248.SchmudgenAlgebra.basis` constructs the `Module.Basis (ℤ × ℤ) ℂ` over $\hat{p}^r \hat{u}^n$ ($r \ge 0, n \in \mathbb{Z}$) and $\hat{x}^s \hat{u}^n$ ($s \ge 1, n \in \mathbb{Z}$) for $q^2 \neq 1$, and `Papers.arxiv_2506_04248.SchmudgenAlgebra.counterexample_remark1_7_nat_powers` proves in `SchmudgenAlgebra 4 2 1` that $\hat{u}^{-1}$ does not lie in the $\mathbb{C}$-span when $n$ is restricted to $\mathbb{N}$.

4. **Commutation identity eq. (28) in Subsection 1.4 (`a-new-q-Heisenberg-algebra.tex` line 451)**:
   - *Source discrepancy*: Line 451 writes $\hat{y}\hat{x}^k = q^k\hat{x}^k\hat{y} + \hbar[k]_{p,q}\hat{x}^{k-1}\hat{z}$ for general $p, q$, whereas under the defining relation (24) $\hat{z}\hat{x} = q^{-1}\hat{x}\hat{z}$ (line 440) the inductive coefficient is $[k]_{q,q}$ rather than $[k]_{p,q}$ (coinciding when $p = q$).
   - *Formalization & counterexample*: `Papers.arxiv_2506_04248.GaddisPQAlgebra.y_mul_x_pow_succ` proves the identity with $[k+1]_{q,q}$, and `Papers.arxiv_2506_04248.GaddisPQAlgebra.counterexample_eq29c` proves in `GaddisPQAlgebra 2 3 1` ($p = 2, q = 3, \hbar = 1, k = 2$) via a 2-dimensional representation that eq. (28) with $[2]_{p,q}$ fails.

5. **Iterated Ore extension in Proposition 1.18 (`a-new-q-Heisenberg-algebra.tex` lines 459–466)**:
   - *Source discrepancy*: Proposition 1.18 claims the skew polynomial structure $R = \Bbbk[\hat{x}][\hat{z}; \sigma_{\hat{z}}, \delta_{\hat{z}}][\hat{y}; \sigma_{\hat{y}}, \delta_{\hat{y}}]$ for general $p, q \in \mathbb{R}^+$ (also writing $\sigma_{\hat{z}}(\hat{y}) = p\hat{y}$ while adjunction puts $\hat{y}$ in the outer extension where $\sigma_{\hat{y}}(\hat{z}) = p^{-1}\hat{z}$). Because eqs. (24)–(26) force $(p^{-1} - q^{-1})\hbar\hat{z}^2 = 0$, the iterated Ore extension exists only when $p = q$ (or $\hbar = 0$).
   - *Formalization & counterexample*: `Papers.arxiv_2506_04248.GaddisOreExtension.equivGaddisPQAlgebra` proves the canonical isomorphism at $p = q$, and `Papers.arxiv_2506_04248.GaddisOreExtension.counterexample_prop1_18_no_sigmaDeriv` proves that whenever $p \neq q$ and $\hbar \neq 0$, no `TauCeti.SigmaDerivation` $\delta_{\hat{y}}$ exists on `GaddisMidOre q` satisfying Proposition 1.18's generator formulas.

6. **3-mode position commutativity in Remark 2.2 (`a-new-q-Heisenberg-algebra.tex` line 652)**:
   - *Source discrepancy*: Remark 2.2 asserts that at $n = l = m = 1, q = 1, \Psi = 1, \Pi = \Phi = 0$, eqs. (39)–(41) recover the classical Heisenberg relations (1) and (2), yet eqs. (39)–(41) impose no commutativity between distinct position generators $\hat{x}_\alpha, \hat{x}_\beta$ (nor between distinct momentum generators), and $\Psi = 1$ omits the Kronecker delta $\delta_{\alpha,\beta}$.
   - *Formalization & counterexample*: `Papers.arxiv_2506_04248.nontrivial_newQHeisenberg_canonical_one` proves nontriviality at literal $\Psi = 1, \Pi = \Phi = 0$, and `Papers.arxiv_2506_04248.counterexample_newQHeisenberg_canonical_not_comm` proves $\hat{x}_0\hat{x}_1 \neq \hat{x}_1\hat{x}_0$ in `NewQHeisenbergAlgebra 1 ℏ 1 1 1 canonicalPsi 0 0`.

7. **Parameter exponent labels in Examples 2.5 and 2.6 (`a-new-q-Heisenberg-algebra.tex` lines 713, 761)**:
   - *Source discrepancy*: In Example 2.5, line 713 lists $m = 1$ in the display summary, whereas line 723 computes with $m = -1$ (since $m = 1, \Pi = 0$ imposes $q\hat{x}\hat{u} = \hat{u}\hat{x}$ rather than $\hat{u}\hat{x} = q^{-1}\hat{x}\hat{u}$). Similarly, in Example 2.6, line 761 states $l = 0$ in the prose summary, whereas line 775 computes with $l = -1$ to recover $\hat{p}\overline{\hat{x}} - q^{-1}\overline{\hat{x}}\hat{p} = -i q^{-1}\hbar$.
   - *Formalization & counterexamples*: `schmudgen_spec_xy` and `wessSchwenk_spec_py` use $m = -1$ and $l = -1$; `Papers.arxiv_2506_04248.SchmudgenAlgebra.counterexample_example2_5_m_eq_one` disproves $m = 1, \Pi = 0$ in `SchmudgenAlgebra 4 2 1`, and `Papers.arxiv_2506_04248.counterexample_example2_6_l_eq_zero` disproves $l = 0, \Phi = q^{-1}\hbar^2$ in `WessSchwenkAlgebra 2 1`.

8. **Summary entries in Table 1 (`a-new-q-Heisenberg-algebra.tex` lines 852–865)**:
   - *Source discrepancy*: Several rows of Table 1 differ from the parameter values established in Definition 1.2, Remark 2.2, and Examples 2.4–2.7:
     - Row 1 (`Classic`, line 852) lists $\Psi = 1$ and $\Phi = 1$ instead of $\Psi = \delta_{\alpha,\beta}$ and $\Phi = 0$ (Definition 1.2 / Remark 2.2, line 652), yielding $[\hat{x}_0, \hat{p}_1] = i \neq 0$ and $[\hat{y}_0, \hat{p}_0] = i \neq 0$ (`Papers.arxiv_2506_04248.counterexample_table1_row1`).
     - Row 2 (`Classic`, line 853) claims `Classic (Definition 1.2)` at $n = l = m = 0, q \neq 1, \Psi = \Pi = \Phi = 0$: while eq. (40) gives $[\hat{x}_\alpha, \hat{y}_\lambda] = 0$ (`classic_comm_spec_xy`), at $q = 2, \hbar = 1$ eq. (39) gives $[\hat{x}_0, \hat{p}_0] = 0 \neq i\hbar$, eq. (41) imposes $\hat{y}_0\hat{p}_0 = 2\hat{p}_0\hat{y}_0$ ($[\hat{y}_0, \hat{p}_0] \neq 0$), and $[\hat{x}_0, \hat{x}_1] \neq 0$ (`Papers.arxiv_2506_04248.counterexample_table1_row2`).
     - Row 3 (`Wess`, line 854) swaps $\Psi$ and $\Pi$ ($\Psi = 0, \Pi = \hbar^2\hat{\Lambda}q^{3/2}$) and sets $m = 0$ instead of $\Psi = \hbar^2\hat{\Lambda}q^{3/2}, \Pi = 0, m = -1$ from Example 2.4 (`Papers.arxiv_2506_04248.counterexample_table1_row3`).
     - Row 9 (`Schmudgen`, line 860) writes $\Psi = (q^{3/2} - q^{-1/2})\hat{u}^{-1}$ with the opposite sign from eq. (43) (`(q^{-1/2} - q^{3/2})\hat{u}^{-1}`, formalized in `schmudgen_spec_xp_pos`), disproved in `Papers.arxiv_2506_04248.SchmudgenAlgebra.counterexample_table1_row9`.
     - Row 14 (`q-\hbar quantization`, line 865) lists $n = -1$ instead of $n = 1$ from Example 2.7, line 819 (`Papers.arxiv_2506_04248.ArefevaVolovichQuantAlgebra.counterexample_table1_row14`).

## Source & Attribution

- **Title**: *A New $q$-Heisenberg Algebra*
- **Author(s)**: Julio Cesar Jaramillo Quiceno
- **Copyright**: Copyright © 2025 Julio Cesar Jaramillo Quiceno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.04248 (`arXiv:2506.04248v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the compiled mathematical definitions, algebraic propositions, iterated Ore extension representations, parameter specializations, and worked examples of `arXiv:2506.04248v1` (`a-new-q-Heisenberg-algebra.tex`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All finitely presented deformed algebras are realized over $\mathbb{C}$ via Mathlib's `FreeAlgebra` and `RingQuot`, connecting directly to `WeylAlgebra`, `TauCeti.QuantumPlane`, `TauCeti.heisenberg`, `UniversalEnvelopingAlgebra`, `TauCeti.StarPolynomial`, `lp (fun _ : ℕ => ℂ) 2`, and `TauCeti.OreExtension`. Both integer exponents $(n, l, m \in \mathbb{Z})$ over general $q \in \mathbb{C} \setminus \{0\}$ and real exponents $(n, l, m \in \mathbb{R})$ over $q, \hbar > 0$ are formalized. Compiled-source discrepancies in summary formulas and Table 1 are documented with compiling counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`a-new-q-Heisenberg-algebra.tex`) | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section 1, Subsections 1.1, 1.3 (Definitions 1.1–1.3, 1.8–1.9, Remark 2.3) | `Papers/arxiv_2506_04248/DeformedAlgebras.lean` | Canonical Heisenberg algebra (with `equivWeylAlgebra`), Hilbert-space representation predicate (`IsCanonicalHeisenbergRep`), Wess's algebra $\mathcal{H}_1^W$ and $*$-algebra (`WessStarAlgebra` via `TauCeti.StarPolynomial` with `nontrivial_of_pos`), and Wess–Schwenk's algebra $\mathcal{H}^{WS}$ with `ofQuantumPlane`. |
| Section 1, Subsection 1.2 (Definition 1.5, Proposition 1.6, Remark 1.7) | `Papers/arxiv_2506_04248/SchmudgenAlgebra.lean` | Schmüdgen's algebra $\mathcal{H}^{SCH}$, quadratic equivalence (`schmudgen_equiv_relations`), explicit `Module.Basis (ℤ × ℤ) ℂ`, nontriviality, and counterexamples to Proposition 1.6 and Remark 1.7. |
| Section 1, Subsections 1.4–1.6 (Definitions 1.11–1.17, 1.19–1.20, 1.22–1.24, Examples 1.21, 1.25) | `Papers/arxiv_2506_04248/EnvelopingAndGeneralized.lean` | Gaddis's $(p,q)$-quantum Heisenberg enveloping algebra $\mathcal{H}_{p,q}$, $(p,q)$-integer identities, Lie enveloping isomorphism (`equivUniversalEnvelopingHeisenberg`), generalized/$q$-generalized Heisenberg algebras, quantum phase space (`equivQuantumPlane`), and Aref'eva–Volovich $q$-$\hbar$ algebras. |
| Section 1 (Propositions 1.4, 1.10) | `Papers/arxiv_2506_04248/OreExtensions.lean` | Iterated Ore extension realizations via `TauCeti.OreExtension` for Wess (`WessOreExtension`) and Wess–Schwenk (`WessSchwenkOreExtension`), canonical isomorphism `equivWessSchwenkAlgebra`, and nontriviality proofs. |
| Section 1, Subsection 1.4 (Proposition 1.18) | `Papers/arxiv_2506_04248/GaddisOre.lean` | Iterated Ore extension realization `GaddisOreExtension` for $\mathcal{H}_{q,q}$, canonical isomorphism `equivGaddisPQAlgebra`, nontriviality, and obstruction `counterexample_prop1_18_no_sigmaDeriv` when $p \neq q$. |
| Section 2 (Definition 2.1, eqs. (39)–(41)) | `Papers/arxiv_2506_04248/NewQHeisenberg.lean` | Unified $(n, l, m, q, \Psi, \Pi, \Phi)$-deformed $q$-$\hbar$ Heisenberg algebra $\boldsymbol{\mathcal{H}}_q$ (`NewQHeisenbergAlgebra` and real-exponent `NewQHeisenbergRealAlgebra`), universal property (`lift`), extensionality (`algHom_ext`), and rescaled commutation identities. |
| Section 2 (Remark 2.2, Examples 2.4–2.7, Table 1) | `Papers/arxiv_2506_04248/Specializations.lean` | Specializations recovering the canonical, Wess, Schmüdgen, Wess–Schwenk, and Aref'eva–Volovich algebras, nontriviality witnesses (`exists_canonicalHeisenbergRep`, `nontrivial_newQHeisenberg_canonical_one`, `nontrivial_newQHeisenberg_wessSchwenk`), and counterexamples to source discrepancies (including Table 1 Rows 1–3, `counterexample_table1_row1`, `counterexample_table1_row2`). |
| Top-level export | `Papers/arxiv_2506_04248.lean` | Re-exports all modules and proves `newQHeisenberg_unifies_specializations`. |
