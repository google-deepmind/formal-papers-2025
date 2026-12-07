# Groups with 5 Nontrivial Conjugacy Classes of Non Self-Normalizing Subgroups Are Solvable (`arXiv:2502.14480v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source paper: Maria Loukaki, *"Groups with 5 nontrivial conjugacy classes of non self-normalizing subgroups are solvable"*, `arXiv:2502.14480v2` (*Results in Mathematics* 81, 2 (2026), DOI `10.1007/s00025-025-02560-w`).

No key theorem or corollary of the paper is false (Theorem A, Corollary 1, Theorem 4, Theorem 5, Lemma 3, and Proposition 2 all hold verbatim). Below are the two minor omitted nondegeneracy hypotheses in preliminary lemmas and one Case-3 proof repair identified and formally resolved during verification:

### 1. Proposition 1, Bullet 1 (`main.tex:125`): Omitted Nontriviality Assumption

- **Compiled claim** (`main.tex:123-125`):
  *"Assume $G$ is a finite group. • If $G \in \mathcal{D}_0$ if and only if $G$ is cyclic of prime order."*
- **Issue**: The trivial group $G = 1$ has no nontrivial subgroups, so $|\mathcal{D}(1)| = 0$ ($1 \in \mathcal{D}_0$), even though $|1| = 1$ is not prime.
- **Formalized counterexample & adjusted formulation** (in [`Basic.lean`](Papers/arxiv_2502_14480/Basic.lean)):
  - Counterexample: `Papers.arxiv_2502_14480.prop_D0_counterexample_punit` (`Group.nonSelfNormalizingClassCount PUnit = 0 ∧ ¬ (Nat.card PUnit).Prime`).
  - Adjusted formulation: `Papers.arxiv_2502_14480.prop_D0_iff` and `Papers.arxiv_2502_14480.prop_D0_iff_isCyclic_and_prime`, adding `[Nontrivial G]`.

### 2. Lemma 2 (`main.tex:135-137`): Omitted Properness Assumption $1 \neq N \lhd G$

- **Compiled claim** (`main.tex:135-137`):
  *"If $N \unlhd G$ with $\mathcal{D}(G/N) = \mathcal{D}(G) - 1$ then $\mathcal{D}_G(N) = \mathcal{D}(N) = 0$ and $N$ is a cyclic group of prime order."*
- **Issue**: The proof invokes Lemma 1 (`main.tex:116-118`), which requires $N$ to be nontrivial and proper ($1 \neq N \lhd G$). Without $N \neq G$, taking $G = C_4$ and $N = G$ satisfies $|\mathcal{D}(G/N)| = |\mathcal{D}(1)| = 0 = 1 - 1 = |\mathcal{D}(G)| - 1$ while $|\mathcal{D}_G(N)| = |\mathcal{D}(N)| = 1 \neq 0$ and $|N| = 4$ is composite. (Over `ℕ`, $N = 1$ with $|\mathcal{D}(G)| = 0$, e.g. $G = C_2$, also triggers truncated subtraction $0 - 1 = 0$; over `ℤ`, $N \neq \bot$ is likewise needed when $N = 1$ is excluded by Lemma 1.)
- **Formalized counterexample, adjusted formulation, & witness** (in [`Basic.lean`](Papers/arxiv_2502_14480/Basic.lean)):
  - Counterexample: `Papers.arxiv_2502_14480.lemma_D_quotient_eq_sub_one_counterexample` (`G = Multiplicative (ZMod 4)`, `N = ⊤`, proving `(D(G/N) : ℤ) = (D(G) : ℤ) - 1` while `D_G(N) ≠ 0`, `D(N) ≠ 0`, and `¬ (Nat.card N).Prime`).
  - Adjusted formulation: `Papers.arxiv_2502_14480.lemma_D_quotient_eq_sub_one`, adding `(hbot : N ≠ ⊥)` and `(htop : N ≠ ⊤)`.
  - Non-vacuity witness: `Papers.arxiv_2502_14480.lemma_D_quotient_eq_sub_one_witness` (the order-$2$ subgroup of `Multiplicative (ZMod 4)`).

### 3. Theorem 5, Case 3 (`main.tex:274`): Quaternion Group $Q_8$ When $|G'| = 8q$

- **Compiled proof text** (`main.tex:274`):
  When $|G'| = p^3 q$ and the Sylow $p$-subgroup $P$ of $G'$ is non-abelian of order $p^3$ (which can occur when $G^{(2)} = P$), the paper notes $P$ *"could be an extra special group of order $p^3$. In this scenario, the center $\mathbf{Z}(P)$ is a normal subgroup of $G$ of order $p$, and any non-central element of $P$ with order $p$ generates another non self-normalizing subgroup of $G$ that is not conjugate to $\mathbf{Z}(P)$."*
- **Issue**: When $p = 2$ and $P \cong Q_8$ (the quaternion group of order $8$), every element of order $2$ in $Q_8$ is central ($\mathbf{Z}(Q_8) = \{-1, 1\}$), so $P$ has **no** non-central element of order $2$.
- **Proof completion** (in `Papers.arxiv_2502_14480.thm_dl` in [`MainTheorems.lean`](Papers/arxiv_2502_14480/MainTheorems.lean)):
  When $p = 2$ and $K = G^{(2)} \cong Q_8$, `thm_dl` still obtains $6$ distinct conjugacy classes of nontrivial non-self-normalizing subgroups of $G$ (contradicting $|\mathcal{D}(G)| = 5$) using the subgroup $Z \sqcup Q$ of order $2q$, where $Z = \mathbf{Z}(K) \trianglelefteq G$ ($|Z| = 2$) and $Q \in \mathrm{Syl}_q(G')$ ($|Q| = q$ odd prime). By Frattini's argument (`Subgroup.not_normalizer_le_of_sylow_normal`), there exists $g \in \mathbf{N}_G(Q) \setminus G'$; since $Z \trianglelefteq G$, $g$ also normalizes $Z \sqcup Q \le G'$ while $g \notin G'$, so $Z \sqcup Q$ is non-self-normalizing in $G$. Its order $2q$ is distinct from the orders $2, 4, 8, q, 8q$ of $Z, P_2, K, Q, G'$, giving the sixth class.

## Source & Attribution

- **Title**: *Groups with 5 nontrivial conjugacy classes of non self-normalizing subgroups are solvable*
- **Author(s)**: Maria Loukaki
- **Copyright**: Copyright © 2025 Maria Loukaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.14480v2 (`arXiv:2502.14480v2`); DOI: https://doi.org/10.1007/s00025-025-02560-w; *Results in Mathematics*, 81, 2 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This folder formalizes **every compiled theorem, proposition, lemma, remark, and corollary** in Maria Loukaki's paper `main.tex` (`arXiv:2502.14480v2`): every finite group $G$ with $|\mathcal{D}(G)| = 5$ conjugacy classes of nontrivial non-self-normalizing subgroups is solvable with derived length at most $3$ (`thm_A`), and consequently every solvable finite group $G$ with $|\mathcal{D}(G)| = n \ge 5$ has derived length at most $n - 2$ (`cor_dl`).

All files compile with zero `sorry`s in `namespace Papers.arxiv_2502_14480` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. Two minor missing boundary hypotheses in preliminary lemmas and one Case-3 proof gap in Theorem 5 (`|G'| = 8q` when `[G', G'] ≅ Q_8`) are documented with concrete counterexamples/repairs in [Formalization Notes](#formalization-notes).

## Axioms

All declarations in `Papers.arxiv_2502_14480` depend only on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) together with one registered `PaperLib` `@[megatheorem]` axiom (recorded in `formalization.yaml`):
- `PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff` (Classification of Finite Simple Groups, used transitively via the three-prime simple group classification and Suzuki/Brauer–Suzuki steps in `SmallD`, `NormalAndSimple`, and `MainTheorems`).

## Module Inventory

| Module | Role |
|---|---|
| [`Basic.lean`](Papers/arxiv_2502_14480/Basic.lean) | Quotient bounds (Lemma 1), $\mathcal{D}_0$ (Proposition 1 bullet 1 + `PUnit` counterexample), Lemma 2 (`C_4` counterexample + repair + witness), Remark 1, Z-group derived length |
| [`SmallSolvable.lean`](Papers/arxiv_2502_14480/SmallSolvable.lean) | Solvability and derived length $\le 2$ for $\mathcal{D}_{\le 3}$ (Proposition 1 bullet 2) and non-abelian $p$-group helpers |
| [`SubgroupOrbitBounds.lean`](Papers/arxiv_2502_14480/SubgroupOrbitBounds.lean) | Subgroup, conjugacy-orbit, normalizer, and class-count helpers for $\mathcal{D}_4$ |
| [`SmallD4MultiPrime.lean`](Papers/arxiv_2502_14480/SmallD4MultiPrime.lean) | Elimination of multi-prime nonabelian commutator subgroups in solvable $\mathcal{D}_4$ groups |
| [`SmallD4Solvable.lean`](Papers/arxiv_2502_14480/SmallD4Solvable.lean) | Dichotomy $\mathrm{dl}(G) \le 2 \lor G \cong \mathrm{SL}_2(\mathbb{F}_3)$ for solvable $\mathcal{D}_4$ groups (Proposition 1 bullet 4) |
| [`ConcreteSmall.lean`](Papers/arxiv_2502_14480/ConcreteSmall.lean) | Sylow lower bounds, $6 \le |\mathcal{D}(G)|$ for orders `{2448, 5616, 6048, 25920}`, `PSL(2, 8)`, `S_5`, `A_6`, exact counts $|\mathcal{D}(A_5)| = 4$, $|\mathcal{D}(\mathrm{SL}_2(3))| = 4$, $|\mathcal{D}(C_{64})| = 5$ |
| [`ConcretePSL.lean`](Papers/arxiv_2502_14480/ConcretePSL.lean) | Simplicity of `PSL(2, ZMod p)` ($p \ge 5$) and $6 \le |\mathcal{D}(\mathrm{PSL}(2, p))|$ for $p \in \{7, 11, 13, 23\}$ |
| [`SmallD.lean`](Papers/arxiv_2502_14480/SmallD.lean) | Uniqueness of $A_5$ among non-solvable $\mathcal{D}_4$ groups (Proposition 1 bullet 3) and combined `prop_D_0_4` |
| [`NormalAndSimple.lean`](Papers/arxiv_2502_14480/NormalAndSimple.lean) | `mulAut_alternatingGroup_fin_five_toPerm_injective`, solvability of proper normal subgroups in $\mathcal{D}_5$ (Lemma 3), and $6 \le |\mathcal{D}(G)|$ for simple $G \not\cong A_5$ (Proposition 2) |
| [`MainTheorems.lean`](Papers/arxiv_2502_14480/MainTheorems.lean) | Main solvability theorem (Theorem 4, `thm_D5_isSolvable`), derived-length bound (Theorem 5, `thm_dl` incl. Frattini `Z ⊔ Q` repair), Theorem A (`thm_A`), Corollary 1 (`cor_dl`), and non-vacuity (`thm_A_nonvacuous`) |

Reusable paper-independent background modules in `PaperLib` supporting this formalization include:
- `PaperLib.GroupTheory.LatticeNormalReflection.{NonSelfNormalizing,ClassCountBounds}`
- `PaperLib.GroupTheory.Finite.BurnsideTransfer`
- `PaperLib.GroupTheory.PGroup.LowExponentDerived`
- `PaperLib.GroupTheory.FiniteSimpleGroup.ThreePrimeClassification`

## Source-to-Lean Correspondence

| Paper Statement | Location (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2502_14480.*`) | Notes |
|---|---|---|---|
| Theorem A | lines 98–100 | `thm_A`, `thm_A_nonvacuous` | Main theorem + $C_{64}$ non-vacuity witness |
| Corollary 1 | lines 103–105, 285–287 | `cor_dl` | Universe-polymorphic induction on $n \ge 5$ |
| Lemma 1 | lines 116–118 | `lemma_D_quotient_add`, `lemma_D_quotient` | Assumes proper nontrivial $N \ne \bot, \top$ |
| Proposition 1 (bullet 1) | line 125 | `prop_D0_iff`, `prop_D0_iff_isCyclic_and_prime`, `prop_D0_counterexample_punit` | Adjusted formulation adds `[Nontrivial G]` (`## Formalization Notes`) |
| Proposition 1 (bullet 2) | line 126 | `prop_D_le_three_isSolvable`, `prop_D_le_three_derivedLength_le_two`, `prop_D_le_three_isSolvable_and_derivedLength_le_two` | $|\mathcal{D}(G)| \le 3$ |
| Proposition 1 (bullet 3) | line 127 | `prop_D_eq_four_not_isSolvable_equiv_alternating_five`, `prop_D_eq_four_not_isSolvable_iff_equiv_alternating_five` | Non-solvable $G \in \mathcal{D}_4 \iff G \cong A_5$ |
| Proposition 1 (bullet 4) | line 128 | `prop_D_eq_four_isSolvable_derivedLength_or_sl2`, `prop_D_0_4` | Solvable $G \in \mathcal{D}_4$: $\mathrm{dl}(G) \le 2 \lor G \cong \mathrm{SL}_2(\mathbb{F}_3)$ |
| Lemma 2 | lines 135–137 | `lemma_D_quotient_eq_sub_one`, `lemma_D_quotient_eq_sub_one_counterexample`, `lemma_D_quotient_eq_sub_one_witness` | Adjusted formulation requires $N \ne \bot, \top$ (`## Formalization Notes`) |
| Remark 1 | lines 144–154 | `remark_normal_cases`, `isZGroup_isMetabelian`, `isZGroup_derivedLength_le_two` | Order classification of proper $N \trianglelefteq G$ for $G \in \mathcal{D}_5$ |
| Lemma 3 | lines 158–178 | `lemma_N_nonsolv` | Proper normal subgroups of $G \in \mathcal{D}_5$ are solvable |
| Proposition 2 | lines 182–229 | `lemma_Simple` | Nonabelian simple $G \not\cong A_5 \implies 6 \le |\mathcal{D}(G)|$ |
| Theorem 4 | lines 233–248 | `thm_D5_isSolvable` | Every $G \in \mathcal{D}_5$ is solvable |
| Theorem 5 | lines 252–281 | `thm_dl` | Derived length $\mathrm{dl}(G) \le 3$ (incl. Case-3 `Q_8` fix, `## Formalization Notes`) |
