# Note on the Induced Metric on Power Sets of Groups (`arXiv:2504.04184v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tatsuhiko Yagasaki, *Note on the induced metric on power sets of groups* (`arXiv:2504.04184v1`, dated `2025-04-05`; `Metric_SG.tex`).

## Formalization Notes

The notes below record minor statement discrepancies and boundary omissions observed in the active
compiled LaTeX source `Metric_SG.tex` (`arXiv:2504.04184v1`, dated
`2025-04-05`) by Tatsuhiko Yagasaki, together with the repaired Lean statements and compiling
counterexamples on concrete groups and $*$-sets satisfying all standing assumptions of the paper.
None of these items affect the paper's main quasi-isometry theorem (Theorem 4.1) or
direct-product isometry theorem (Proposition 4.3). Text after `\end{document}` in `macro.tex`
(line 117) is excluded.

---

### 1. Discrete-Closed Finiteness in Hausdorff Comparison (Fact 2.4)

- **Source location**: `Metric_SG.tex`, Section 2.2, Fact 2.4 (`arXiv:2504.04184v1`).
- **Note**: The paper assumes only that $J \subseteq \mathbb{R}_{\ge 0}$ is discrete to conclude that $J_{\le r} = \{k \in J \mid k \le r\}$ is finite for every $r \ge 0$. A discrete subset of $\mathbb{R}_{\ge 0}$ with an accumulation point in $[0, r]$ outside $J$ can have infinite $J_{\le r}$.
- **Amended formalization**: `Metric.asymNbhd_eq_floorIn`, `Metric.asymHausdorff_values_discrete`, and `Metric.asymHausdorffNbhd_eq_asymNbhd_discrete` in [AsymmetricMetric.lean](Papers/arxiv_2504_04184/AsymmetricMetric.lean) state the discrete-valued Hausdorff comparison under the sharp hypothesis `∀ r : ℝ≥0, {k ∈ J | k ≤ r}.Finite`, and `Metric.finite_sep_le_of_isClosed_discrete` proves this finiteness whenever `J` is both closed and discrete (`IsClosed J` and `DiscreteTopology J`).

---

### 2. Nonempty Conjugation Set in Conjugation-Invariance Identities (Fact 3.1(6)(iii))

- **Source location**: `Metric_SG.tex`, Section 3.1, Fact 3.1(6)(iii) (`arXiv:2504.04184v1`).
- **Note**: Fact 3.1(6)(iii) states ${}^T S = S^T = S$ for a conjugation-invariant subset $S \subseteq G$ without requiring $T$ to be nonempty; when $T = \emptyset$ and $S \neq \emptyset$, ${}^\emptyset S = S^\emptyset = \emptyset \neq S$.
- **Amended formalization**: `Group.IsConjInvSet.conjSet_eq` and `Group.IsConjInvSet.leftConjSet_eq` in [GroupSubsets.lean](Papers/arxiv_2504_04184/GroupSubsets.lean) include the hypothesis `T.Nonempty`, while the commutation law `Group.IsConjInvSet.mul_comm` ($S T = T S$) is proved unconditionally.

---

### 3. Kernel Exclusion in Quotient Pushforward (Fact 4.2(3))

- **Source location**: `Metric_SG.tex`, Section 4.1, Fact 4.2(3) (line 881; `arXiv:2504.04184v1`).
- **Note**: Fact 4.2(2) (lines 878–879) restricts $f_*$ to $\mathcal{S}(G)^* - \mathcal{S}(K)$ so that images lie in $\mathcal{S}(H)^*$, whereas Fact 4.2(3) (line 881) writes $\widetilde{f}_* : (\widetilde{\mathcal{S}}(G)^*, \widehat{\rho}) \to (\widetilde{\mathcal{S}}(H)^*, \widehat{\rho})$ without subtracting $\widetilde{\mathcal{S}}(K)$. When $K = \ker f$ is nontrivial and $S \subseteq K$ is nontrivial ($S \not\subseteq \{e\}$), $[S] \in \widetilde{\mathcal{S}}(G)^*$ maps to $[f(S)] = [\{e\}] \notin \widetilde{\mathcal{S}}(H)^*$.
- **Lean counterexample**: `Group.quotMapSet_not_nonTriv_counterexample` in [HomomorphismMetric.lean](Papers/arxiv_2504_04184/HomomorphismMetric.lean) exhibits $[S] \in \widetilde{\mathcal{S}}(G)^*$ on $f = \mathrm{fst} : C_2 \times C_2 \to C_2$ whose image under $\widetilde{f}_*$ fails `IsNonTrivQuot`.
- **Amended formalization**: `Group.quotMapSet_isAsymOneLipschitz_quotRho` proves the 1-Lipschitz bound unconditionally on all of `QuotSubsets G`, and `Group.quotMapSet_nonTriv_isAsymOneLipschitz` proves the typed 1-Lipschitz map from $\widetilde{\mathcal{S}}(G)^* \setminus \widetilde{\mathcal{S}}(K)$ to $\widetilde{\mathcal{S}}(H)^*$.

---

### 4. Preimage Word-Length Identity When $e \notin S$ and $e \in A$ (Fact 4.2(4)(i))

- **Source location**: `Metric_SG.tex`, Section 4.1, Fact 4.2(4)(i) (line 887; `arXiv:2504.04184v1`).
- **Note**: For a surjective homomorphism $f : G \to H$ and arbitrary $S \subseteq H$, $A \in \mathcal{S}(H)^*$, line 887 states $(\nu_{f^{-1}(S)})_H(f^{-1}(A)) = (\nu_S)_H(A)$. Because $f^{-1}(S^{\le n}) = (f^{-1}(S))^{\le n} \cup K$ (Fact 4.1 \[II\](2)(ii), line 838), when $e \notin S$, $e \in A$, and $K = \ker f \ne \{e\}$, the preimage $f^{-1}(A)$ contains $K$ while $(f^{-1}(S))^{\le 1} = \{e\} \cup f^{-1}(S)$ omits $K \setminus \{e\}$.
- **Lean counterexample**: `Group.nuH_comapSet_ne_counterexample` in [HomomorphismMetric.lean](Papers/arxiv_2504_04184/HomomorphismMetric.lean) takes $f = \mathrm{fst} : C_2 \times C_2 \to C_2$, $S = \{b\}$, and $A = \{1, b\} \in \mathcal{S}(H)^*$, where $(\nu_S)_H(A) = 1$ while $(\nu_{f^{-1}(S)})_H(f^{-1}(A)) = 2$.
- **Amended formalization**: `Group.nuH_comapSet_eq_of_one_mem_or_notMem` in [HomomorphismMetric.lean](Papers/arxiv_2504_04184/HomomorphismMetric.lean) proves equality whenever $1 \in S$ or $1 \notin A$ (or $\ker f = \bot$), which covers all of $\mathcal{S}''(H)^*$ in Fact 4.2(5) and all downstream results.

---

### 5. Boundary Case $m = 0$ in Kernel-Bounded Section (`Corollary 4.1` \[II\](1))

- **Source location**: `Metric_SG.tex`, Section 4.1, Notation 4.2 and Corollary 4.1 \[II\](1) (lines 912 and 926–936; `arXiv:2504.04184v1`).
- **Note**: Condition $Q_m : K \subseteq T^{\le m}$ is introduced for $m \in \mathbb{Z}_{\ge 0}$, and Corollary 4.1 \[II\](1) states that $f^* : \mathcal{S}''(H)^* \to \mathcal{S}''_{Q_m}(G)^* - \mathcal{S}(K)$ is a section of $f_*$. At $m = 0$, $T^{\le 0} = \{e\}$, so $K \subseteq T^{\le 0}$ fails whenever $K = \ker f \ne \{e\}$.
- **Lean counterexample**: `Group.not_hasKerBound_zero_counterexample` in [HomomorphismMetric.lean](Papers/arxiv_2504_04184/HomomorphismMetric.lean) verifies on $f = \mathrm{fst} : C_2 \times C_2 \to C_2$ that $f^*(S) \notin \mathcal{S}''_{Q_0}(G)$.
- **Amended formalization**: `Group.isMulQuasiIsometry_mapSet_kerBound` and `Group.isAsymQuasiIsometry_mapSet_kerBound` in [HomomorphismMetric.lean](Papers/arxiv_2504_04184/HomomorphismMetric.lean) prove the section and quasi-isometry under $1 \le m \lor \ker f = \bot$.

---

### 6. Nontriviality of Codomain in Finite-Kernel `fg` Quasi-Isometry (Corollary 4.1 \[II\](2)(ii))

- **Source location**: `Metric_SG.tex`, Section 4.1, Corollary 4.1 \[II\](2)(ii) (lines 942–949; `arXiv:2504.04184v1`).
- **Note**: The statement $f_* : (\mathcal{S}''_{fg, R}(G)^*, \widehat{\nu}_H) \to (\mathcal{S}''_{fg}(H)^*, \widehat{\nu}_H)$ requires $H$ to be nontrivial so that $f(T)$ is non-trivial ($f(T) \not\subseteq \{e\}$) and lands in $\mathcal{S}''_{fg}(H)^*$.
- **Amended formalization**: `Group.isMulQuasiIsometry_mapSet_fg_generatesKer` and `Group.isAsymQuasiIsometry_mapSet_fg_generatesKer` in [HomomorphismMetric.lean](Papers/arxiv_2504_04184/HomomorphismMetric.lean) include `[Nontrivial H]`.

---

### 7. Inversion-Preserving Set-Theoretic Sections (Fact 4.3(2)(iv))

- **Source location**: `Metric_SG.tex`, Section 4.2, Fact 4.3(2)(iv) (lines 1032–1034; `arXiv:2504.04184v1`).
- **Note**: For an epimorphism $f : G \to H$ between nontrivial groups, line 1032 asserts the existence of a set-theoretic section $g : H \to G$ of $f$ satisfying $g(e) = e$ and $g(x^{-1}) = g(x)^{-1}$ for all $x \in H$. If $x \in H$ satisfies $x^2 = e$ ($x^{-1} = x$), any such section must satisfy $g(x)^2 = e$, which is impossible when the coset $f^{-1}(x)$ contains no involution.
- **Lean counterexample**: `Group.not_exists_symm_section_zmod4_to_zmod2` in [NFGQuasiIsometry.lean](Papers/arxiv_2504_04184/NFGQuasiIsometry.lean) shows that the canonical epimorphism $C_4 \to C_2$ (`Multiplicative (ZMod 4) →* Multiplicative (ZMod 2)`) admits no section $g$ with $g(x^{-1}) = g(x)^{-1}$.
- **Amended formalization**: `Group.exists_symm_section_iff` in [NFGQuasiIsometry.lean](Papers/arxiv_2504_04184/NFGQuasiIsometry.lean) proves that a section $g$ with $g(1) = 1$ and $\forall x, g(x^{-1}) = g(x)^{-1}$ exists if and only if every element $x \in H$ with $x^2 = 1$ lifts to $y \in G$ with $f(y) = x$ and $y^2 = 1$. Meanwhile, `Group.exists_section_one` constructs an identity-preserving section unconditionally and proves Fact 4.3(1), (2)(i)–(iii), (3), (4) and Theorem 4.1 without extra hypotheses, since $C_{\theta(A)}$ (`symmConjClosure`) is already symmetric.

---

### 8. Symmetry Preservation under $\psi'_L(S, U) = S^L U$ (Proposition 4.2 \[II\](2)(i)(b),(d))

- **Source location**: `Metric_SG.tex`, Section 4.3, Proposition 4.2 \[II\](2)(i)(b),(d) (lines 1349–1355; `arXiv:2504.04184v1`).
- **Note**: For an arbitrary $L \in \mathcal{S}''(K)$ (and $L \in \mathcal{S}''_f(K)$ in (d)), Proposition 4.2 \[II\](2)(i) states that $\psi'_L(S, U) = S^L U$ preserves symmetry ($P = s$) and finite symmetric generation ($P = fg$). The proof (line 1353) writes $(S^K U)^{-1} = U S^K = S^K U$, replacing $L$ by $K$ and appealing to Fact 3.1(1)(vi) ($L U \cup L U^{-1} \subseteq L \implies S^L U = U S^L$). When $L \ne K$ (for instance $L = \{e\}$, matching Fact 4.4(3)(ii) on line 1244 where $S U$ is only stated to lie in $\mathcal{S}''_{f, g}(G)$), $S^L U$ need not be closed under inversion.
- **Lean counterexample**: `Group.sdPsiPrime_not_isSymm_counterexample` in [SemidirectProductMetric.lean](Papers/arxiv_2504_04184/SemidirectProductMetric.lean) constructs the finite semidirect product $(C_3 \times C_3) \rtimes C_2$ (with $C_2$ swapping coordinates), $L = \{1\} \in \mathcal{S}''_f(K)$, $S \in \mathcal{S}''_{fg}(H)^*$, and $U \in \mathcal{S}''_{fg}(K)^*$ such that $\psi'_L(S, U) = S U$ is neither symmetric nor in $\mathcal{S}''_{fg}(G)$.
- **Amended formalization**: `Group.sdPsiPrime_isSymmSet_of_conjSet_mul_comm`, `Group.sdPsiPrime_isSymmSet_of_mul_subset`, and `Group.sdPsiPrime_isFGSet_of_mul_subset` in [SemidirectProductMetric.lean](Papers/arxiv_2504_04184/SemidirectProductMetric.lean) prove $P = s$ and $P = fg$ under $S^L U = U S^L$ or $L U \subseteq L$ (covering $L = K$ and the direct product $G = H \times K$ in Proposition 4.3).

---

### 9. Trivial Subset $T \subseteq \{e\}$ in Action Word-Metric Comparison (Fact 5.3(2))

- **Source location**: `Metric_SG.tex`, Section 5.1, Fact 5.3(2) (line 1541; `arXiv:2504.04184v1`).
- **Note**: Line 1541 states $d_S^X \le \nu_H(S, T)\, d_T^X$ for all $S, T \in \mathcal{S}(G)$ with the convention $\infty \cdot 0 = 0$. When $T \subseteq \{e\}$ ($T = \emptyset$ or $T = \{e\}$), $\nu_H(S, T) = 0$ by Definition 3.3(2)(ii) (line 620), while for $x \ne y$ one has $d_T^X(x, y) = \infty$, yielding $\nu_H(S, T) \cdot d_T^X(x, y) = 0 \cdot \infty = 0 < d_S^X(x, y)$.
- **Lean counterexample**: `MulAction.actionWordDist_le_nuH_mul_counterexample` in [GroupActionMetric.lean](Papers/arxiv_2504_04184/GroupActionMetric.lean) exhibits $S, T \subseteq G$ on any nontrivial group $G$ acting on itself by right translation where $d_S^G(1, g) = 1 > 0 = \nu_H(S, T) \cdot d_T^G(1, g)$.
- **Amended formalization**: `MulAction.actionWordDist_le_nuH_mul` and `MulAction.actionWordDist_le_nuH_mul_of_ne_top` in [GroupActionMetric.lean](Papers/arxiv_2504_04184/GroupActionMetric.lean) prove $d_S^X \le \nu_H(S, T)\, d_T^X$ whenever $T \in \mathcal{S}(G)^*$ (`Group.IsNonTrivSubset T`) or $d_T^X(x, y) \ne \infty$, which suffices for all of Proposition 5.1.

---

### 10. Orbit-Only Branch $S = F^R$ in Finite-Difference $*$-Set Family (`Example 6.2` (2))

- **Source location**: `Metric_SG.tex`, Section 6.3, Example 6.2(2) (lines 1957–1970; `arXiv:2504.04184v1`).
- **Note**: Line 1958 defines $\mathcal{S}_{\phi\text{-}g}(X; \text{finite rel } F_0)$ allowing both $S = F^R$ and $S = F \cup F^R$ for $F \in \mathcal{S}(X; \text{finite rel } F_0)^\times$, where $(R, \star)$ is a general magma acting by $\phi : R \to \mathrm{End}(X)$ without assuming an identity element. The proof on line 1965 assumes $S = F \cup F^R$ to deduce $G \setminus S \subseteq G \setminus F$. When $R$ has no element acting as $\mathrm{id}_X$, a generating set of the form $S = F^R$ can omit infinitely many elements of $F$ of unbounded $S$-word length.
- **Lean counterexample**: `Algebra.StarSet.exists_counterexample_phiFiniteRel` in [StarSet.lean](Papers/arxiv_2504_04184/StarSet.lean) takes $X = (\mathbb{N} \to_0 \mathbb{Z}, +)$, $R = (\mathbb{N}_+, +)$ acting by left shifts, $F_0 = \{k e_0 \mid k \in \mathbb{Z}\} \cup \{\pm e_n \mid n \ge 1\}$, $S = F_0^R$, and $T = F_0 \cup F_0^R$, proving $S, T \in \mathcal{S}_{\phi\text{-}g}(X; \text{finite rel } F_0)$ while $\nu_H(S, T) = \infty$ and $\widehat{\rho}(S, T) = \infty$.
- **Amended formalization**: `Algebra.StarSet.rhoSym_lt_top_phiFiniteRel_union` and `Algebra.StarSet.rhoSym_lt_top_phiFiniteRel_of_exists_id` in [StarSet.lean](Papers/arxiv_2504_04184/StarSet.lean) prove $\widehat{\rho}(S, T) < \infty$ both for the $F \cup F^R$ family unconditionally and for the full $F^R \lor F \cup F^R$ family when $\exists e \in R, \phi(e) = \mathrm{id}_X$.

## Source & Attribution

- **Title**: Note on the induced metric on power sets of groups
- **Author**: Tatsuhiko Yagasaki (Professor Emeritus, Kyoto Institute of Technology, Kyoto, Japan)
- **Source**: `arXiv:2504.04184v1` ([https://arxiv.org/abs/2504.04184](https://arxiv.org/abs/2504.04184)), `arXiv math.GR (2025)`, publication date `2025-04-05`
- **Copyright**: Copyright © 2025 Tatsuhiko Yagasaki (retained by the author under the license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2504.04184.lean` and `Papers/arxiv-2504.04184/*.lean`), together with `README.md`, are an AI-generated formalization adapted from `Metric_SG.tex`.
- **Non-Endorsement**: No endorsement by or affiliation with Tatsuhiko Yagasaki or the licensor is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration in `Papers.arxiv_2504_04184` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or unproven conjectures.
- **Coverage**: All mathematical definitions, facts, propositions, corollaries, examples, and the main theorem across Sections 2–6 of `Metric_SG.tex` are formalized (Section 1 is the introductory overview; post-`\end{document}` macro lines in `macro.tex` after line 117 are excluded).
- **Carriers**:
  - Extended additive and multiplicative distances take values in `ℝ≥0∞`, connected on `[1, ∞]` via `Metric.asymExp` and `Metric.asymLog`.
  - Group subsets, subgroups, normal closures, group homomorphisms, internal and external semidirect products, right group actions, and quandles are formalized directly on `Set G`, `Subgroup G`, `G →* H`, `H.IsComplement' K`, `SemidirectProduct`, `MulAction Gᵐᵒᵖ X`, and `Quandle X`.
  - Sets with indexed binary operations ($*$-sets) and mixed parenthesized products are formalized via `Algebra.StarSet X ι` and `Algebra.StarExpr ι X`.
- **Statement discrepancies**: Minor boundary and hypothesis omissions in intermediate statements of `Metric_SG.tex` (`arXiv:2504.04184v1`) — none of which affect Theorem 4.1 or Proposition 4.3 — are documented with amended statements and compiling counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`Metric_SG.tex`, `arXiv:2504.04184v1`) | Lines | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Entire note | [../arxiv-2504.04184.lean](Papers/arxiv_2504_04184/) | Re-exports all eight submodules |
| §2.1–2.2 Asymmetric metrics, function-space metrics $\mu, \lambda$, Hausdorff metric $d_H$, discrete codomains (Definitions 2.1–2.2, Notation 2.5) | 78–370 | [AsymmetricMetric.lean](Papers/arxiv_2504_04184/AsymmetricMetric.lean) | `Metric.IsAsymMetric`, `Metric.IsMulAsymMetric`, `Metric.symmetrize`, `Metric.asymExp`, `Metric.asymLog`, `Metric.IsAsymQuasiIsometry`, `Metric.IsMulQuasiIsometry`, `Metric.funcAddMetric`, `Metric.funcMulMetric`, `Metric.asymHausdorff`, `Metric.IsAsymClosed`, `Metric.floorIn` |
| §3.1 Group subset operations, closures, families, quotient $\widetilde{\mathcal{S}}(G)$ (Definition 3.1, Notation 3.3, Fact 3.1) & §4.1 Fact 4.1 | 373–565, 801–851 | [GroupSubsets.lean](Papers/arxiv_2504_04184/GroupSubsets.lean) | `Group.IsGroupNorm`, `Group.setPowLe`, `Group.setPowInf`, `Group.conjSet`, `Group.symmConjClosure`, `Group.IsFGSet`, `Group.IsNFGSet`, `Group.QuotSubsets`, `Group.subsetsWithoutOneEquivWithOne`, `Group.union_normalSubgroup_pow`, `Group.preimage_setPowLe_of_surjective` |
| §3.2 Word metric $d_S$, word length $\nu_S$, power-set metrics $\nu_H, \rho, \widehat{\rho}$, function-space embedding (Definition 3.2, Facts 3.2–3.3, Example 3.1) | 566–787 | [PowerSetMetric.lean](Papers/arxiv_2504_04184/PowerSetMetric.lean) | `Group.wordDist`, `Group.wordLen`, `Group.nuH`, `Group.rho`, `Group.symRho`, `Group.quotNuH`, `Group.leftInvFuncEquiv`, `Group.funcMulMetric_wordLen_eq_nuH`, `Group.wordLenLogMap`, `Group.wordDistLogMap`, `Group.symRho_lt_top_of_isNFGSet` |
| §4.1 Homomorphism pushforward/pullback $f_*, \widetilde{f}_*, f^*$, kernel-bounded & finite-kernel quasi-isometries (Fact 4.2, Proposition 4.1) | 853–972 | [HomomorphismMetric.lean](Papers/arxiv_2504_04184/HomomorphismMetric.lean) | `Group.mapSet`, `Group.quotMapSet`, `Group.comapSet`, `Group.symNuH_comapSet_mapSet_le`, `Group.HasKerBound`, `Group.GeneratesKer`, `Group.isAsymIsometry_mapSet_of_bijective`, `Group.isAsymQuasiIsometry_mapSet_kerBound`, `Group.isAsymQuasiIsometry_mapSet_generatesKer`, `Group.isAsymQuasiIsometry_mapSet_fg_generatesKer` |
| §4.2 Subset lifts, $\chi/\omega$ bijections, normal-generation invariants, $\mathcal{S}''_{nfg}$ quasi-isometry theorem (Fact 4.3, Theorem 4.1) | 973–1204 | [NFGQuasiIsometry.lean](Papers/arxiv_2504_04184/NFGQuasiIsometry.lean) | `Group.IsSubsetLift`, `Group.liftKerMap`, `Group.chiEquiv`, `Group.exists_symm_section_iff`, `Group.normalRank`, `Group.diamNFG`, `Group.deltaNFG`, `Group.IsWeakUniformlyFNG`, `Group.nfgSection_surjective_oneLipschitz`, `Group.nfgQuasiIsometry_of_isWeakUniformlyFNG`, `Group.nfgQuasiIsometry_permFin3_sign` |
| §4.3 Internal semidirect & direct products, $\phi, \psi_L, \psi'_L$, $\mu, \mu'$ bounds (Fact 4.4, Proposition 4.2, Fact 4.6, Proposition 4.3) | 1205–1433 | [SemidirectProductMetric.lean](Papers/arxiv_2504_04184/SemidirectProductMetric.lean) | `Group.sdProjH`, `Group.sdProjK`, `Group.sdPhi`, `Group.sdPsi`, `Group.sdPsiPrime`, `Group.sdMu_eq_max`, `Group.sdMuPrime_bounds`, `Group.directProd_mu_eq_prodNuH`, `Group.directProd_psi_isAsymIsometric_symRho`, `Group.directProd_psi_and_psiPrime_preserves_all` |
| §5.1–5.2 Word metrics in right group actions, quandle symmetries, equivariant symmetries (Facts 5.2–5.3, Fact 5.5, Example 5.2) | 1434–1704 | [GroupActionMetric.lean](Papers/arxiv_2504_04184/GroupActionMetric.lean) | `MulAction.orbitMap`, `MulAction.setRightAct`, `MulAction.actionWordDist`, `MulAction.quandleInn`, `MulAction.quandleDis`, `MulAction.actionWordDist_le_nuH_mul`, `MulAction.actionLogDistMap`, `MulAction.RightActionHom`, `MulAction.canonicalInnerAntiHom` |
| §6.1–6.3 Word length and word metrics on $*$-sets, $\phi$-symmetries (Example 6.1) | 1705–1973 | [StarSet.lean](Papers/arxiv_2504_04184/StarSet.lean) | `Algebra.StarSet`, `Algebra.StarExpr`, `Algebra.StarSet.pow`, `Algebra.StarSet.closure_eq_powInf`, `Algebra.StarSet.wordLength`, `Algebra.StarSet.nuH`, `Algebra.StarSet.wordDist`, `Algebra.StarSet.wordDistLeft`, `Algebra.StarSet.rhoSym_lt_top_phiFg`, `Algebra.StarSet.rhoSym_lt_top_phiFiniteRel_union` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib
lake exe axioms --module 'Papers.arxiv_2504_04184'
```
