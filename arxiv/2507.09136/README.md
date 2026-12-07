# Complexity of the Variable-Free Fragments of Non-Normal Modal Logics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All theorem, proposition, and corollary statements in A. Kudinov and M. Rybakov, *"Complexity of the variable-free fragments of non-normal modal logics (extended version)"* (`arXiv:2507.09136v1`, `main-3-eng-ds-3-arXiv.tex`), hold unconditionally as stated. During formalization, several minor typographical slips were identified in the explicit proof constructions of Theorems 1–3; each is documented below together with a compiling Kripke-frame counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2507_09136/ErrataCounterexamples.lean) and the sharp repaired construction formalized in [`FrameReductions.lean`](Papers/arxiv_2507_09136/FrameReductions.lean).

---

### 1. Theorem 1 Proof — Valuation Parity in the Two-Variable $\mathrm{Grz.3}$ Reduction

- **Source location**: `arXiv:2507.09136v1` (`main-3-eng-ds-3-arXiv.tex`, lines 183–194, proof of Theorem 1).
- **Note**: On the relational Kripke frame $F = \langle \omega \cup \{\omega\}, \geqslant \rangle$ (which validates $\mathrm{Grz.3}$), the proof defines
  $$k \models q \iff k \text{ is even}, \qquad k \models p \iff k \text{ is even and } v(p_k) = 1$$
  (leaving $p, q$ false at $\omega$) and asserts $\omega \models \beta_k \iff v(p_k) = 1$ for every $k \in \mathbb{N}$, where $\delta_0 = \Box q$, $\delta_{n+1} = q \wedge \Diamond(\neg q \wedge \Diamond \delta_n)$, $\alpha_n = \delta_n \wedge \neg \delta_{n+1}$, and $\beta_n = \Diamond(p \wedge \alpha_n)$. Under this unscaled valuation:
  - At finite worlds $n \in \omega$, $0 \models \delta_0$ (since $0 \geqslant 0$ and $0 \models q$) while $n \not\models \delta_0$ for all $n \ge 1$ (since $n \geqslant 1$ and $1 \not\models q$). By induction on $m$, a finite world $n \in \omega$ satisfies $\delta_m$ if and only if $n = 2j$ for some $j \ge m$, so $\alpha_k = \delta_k \wedge \neg \delta_{k+1}$ isolates the even world $n = 2k$ rather than $n = k$.
  - At $\omega$, $\delta_0 = \Box q$ fails (since $\omega \geqslant 1$ and $1 \not\models q$), and for every $m \ge 1$ we also have $\omega \not\models \delta_m$ because $\delta_m = q \wedge \Diamond(\neg q \wedge \Diamond \delta_{m-1})$ has $q$ as a conjunct while $\omega \not\models q$. Thus $\omega \not\models \alpha_k$ for all $k \in \mathbb{N}$ (and even if $\omega \models \delta_m$ held for all $m \ge 1$, $\alpha_k = \delta_k \wedge \neg \delta_{k+1}$ would still fail at $\omega$), so only the finite world $2k$ witnesses $\beta_k = \Diamond(p \wedge \alpha_k)$ at $\omega$.
  - Because $\alpha_k$ holds at the finite world $2k$ (where $2k \models p \iff v(p_{2k}) = 1$) rather than at $k$, $\omega \models \beta_k = \Diamond(p \wedge \alpha_k)$ tests $v(p_{2k}) = 1$ instead of $v(p_k) = 1$; in particular, $\omega \models \beta_1$ holds whenever $v(p_2) = 1$, even if $v(p_1) = 0$.
- **Lean counterexample**: `Papers.arxiv_2507_09136.Errata.thm1_lit_counterexample` and `thm1_lit_counterexample_ext` in [`ErrataCounterexamples.lean`](Papers/arxiv_2507_09136/ErrataCounterexamples.lean) construct `frameThm1` (proved to validate `logicGrz3` in `validOnFrame_logicGrz3_frameThm1`) and `valThm1_lit`, showing that for $v(1) = \mathrm{false}$ and $v(2) = \mathrm{true}$, $\omega \models \beta_1$ holds while $v(1) = \mathrm{false}$.
- **Formalization**: Scale the variable index by $2k$ and restrict $q$ to finite even worlds (`val1` in [`FrameReductions.lean`](Papers/arxiv_2507_09136/FrameReductions.lean)):
  $$x \models q \iff \exists j \in \mathbb{N},\; x = 2j, \qquad x \models p \iff \exists k \in \mathbb{N},\; x = 2k \land v(p_k) = 1.$$
  Then $\delta_n$ holds at $x$ iff $x = 2j$ with $j \ge n$, $\alpha_n$ holds exclusively at $x = 2n$, and $\omega \models \beta_k \iff v(p_k) = 1$ holds for all $k \in \mathbb{N}$ (`thm1_subst_equiv`).

---

### 2. Theorem 2 Proof — Recursive Formula Definition in the One-Variable $\mathrm{GL.3}$ Reduction

- **Source location**: `arXiv:2507.09136v1` (`main-3-eng-ds-3-arXiv.tex`, lines 207–209, proof of Theorem 2).
- **Note**: In the recursive definition of the one-variable formulas, line 208 writes
  $$\delta'_0 = \Box \bot, \qquad \delta'_{n+1} = \Diamond \delta_n,$$
  referring to $\delta_n$ (the two-variable formula from Theorem 1, which uses $q$) rather than $\delta'_n$. As written, $\beta'_n = \Diamond(p \wedge \alpha'_n)$ uses two variables ($p$ and $q$) instead of one, and under the proof's one-variable valuation (where $q$ is empty), $\delta_n$ is false everywhere for all $n \ge 1$, so $\delta'_{n+1} = \Diamond \delta_n$ is false everywhere for $n \ge 1$. Thus $\alpha'_1 = \delta'_1 \wedge \neg \delta'_2$ holds at every world $k \ge 1$ (giving $\omega \models \beta'_1$ when $v(p_1) = 0$ and $v(p_2) = 1$), while $\alpha'_k$ is false everywhere for all $k \ge 2$ (giving $\omega \not\models \beta'_k$ even when $v(p_k) = 1$).
- **Lean counterexample**: `Papers.arxiv_2507_09136.Errata.thm2_lit_not_usesVarsLt_one`, `thm2_lit_beta1_counterexample`, and `thm2_lit_beta2_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2507_09136/ErrataCounterexamples.lean) on the relational frame $F' = \langle \omega \cup \{\omega\}, > \rangle$ (`validOnFrame_logicGL3_frameThm2`).
- **Formalization**: Replace $\delta_n$ by $\delta'_n$ in the recursion: $\delta'_0 = \Box \bot$ and $\delta'_{n+1} = \Diamond \delta'_n$ (`delta2` in [`FrameReductions.lean`](Papers/arxiv_2507_09136/FrameReductions.lean)). Then $\beta'_k$ uses only the single variable $p$ (`usesVarsLt_subst2`), $\alpha'_n$ holds exclusively at world $n$, and $\omega \models \beta'_k \iff v(p_k) = 1$ holds for all $k \in \mathbb{N}$ (`thm2_subst_equiv`).

---

### 3. Theorem 3 Proof — Variable-Free Formula, Frame Relation, and Index Range in the $\mathrm{wGrz}$ Reduction

- **Source location**: `arXiv:2507.09136v1` (`main-3-eng-ds-3-arXiv.tex`, lines 262–264 and 289–302, proof of Theorem 3).
- **Discrepancies**:
  1. **Formula $\beta''_n$ (line 263)**: Line 263 writes $\beta''_n = \Diamond(p \wedge \alpha'_n)$, which still contains the propositional variable $p$ and uses $\alpha'_n$ rather than $\alpha''_n$. Under an empty valuation for $p$, $\beta''_n$ is false at every world regardless of $v$.
  2. **Frame relation $R$ (lines 291–296)**: The relation $R$ on $W = \{w, w^*\} \cup \{w^k_m : k \in \mathbb{N}^+, 0 \le m \le k\}$ is written as the union of four edge sets:
     - First, $R$ as written is not transitive (for instance $(w^k_0, w^k_1) \in R$ and $(w^k_1, w^k_2) \in R$ without $(w^k_0, w^k_2) \in R$, and $(w^k_0, w^k_1) \in R$ without $(w^k_1, w^*) \in R$), so $F''$ does not validate axiom $(4)$ or $\mathrm{wGrz}$.
     - Second, closing $R$ transitively without adding the reflexive loop $(w^*, w^*)$ makes $w^*$ a dead end ($w^* \not\models \Diamond\top$), which gives a counterexample to $\Diamond\Box^+\Diamond\top$ at every world and hence makes $\Diamond\alpha''_k$ false at $w$ for every $k \ge 1$.
     - Third, the first disjunct $\{(w, x) : x \in W \setminus \{w\}\}$ places $(w, w^k_0) \in R$ for *every* $k \in \mathbb{N}^+$ unconditionally, overriding the fourth disjunct $\{(w, w^k_0) : v(p_k) = 1\}$ and making $w \models \Diamond\alpha''_k$ hold even when $v(p_k) = 0$.
  3. **Index range for $k$ (line 298)**: Line 298 states $w \models \beta''_k \iff v(p_k) = 1$ for each $k \in \mathbb{N}$, whereas lines 259, 266, and 291 index the construction over $k \in \mathbb{N}^+ = \{1, 2, \dots\}$; at $k = 0$, $\alpha''_0$ contains both $\Diamond\Box^+\Diamond\top$ (requiring a successor) and $\delta'_0 = \Box\bot$ (forbidding any successor), so $\Diamond\alpha''_0$ is unsatisfiable on every frame.
- **Lean counterexamples**: `Papers.arxiv_2507_09136.Errata.thm3_lit_not_isVarFree`, `thm3_lit_emptyVal_counterexample`, `thm3_lit_not_validOnFrame_logicWGrz`, `thm3_transNoLoop_counterexample`, `thm3_withLoopLiteralW_counterexample`, and `thm3_repaired_k0_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2507_09136/ErrataCounterexamples.lean).
- **Formalization**: Define $\beta''_n = \Diamond \alpha''_n$ (`beta3` in [`FrameReductions.lean`](Papers/arxiv_2507_09136/FrameReductions.lean)), index propositional variables via $k \mapsto k + 1 \in \mathbb{N}^+$ (`subst3`), and define $R$ (`frameThm3 v`) with the reflexive loop $(w^*, w^*)$, strict order $m < m'$ along each chain $\{w^k_0, \dots, w^k_k\}$, edges $(w^k_m, w^*)$ from every chain node to $w^*$, and root edges $(w, w^*)$, $(w, w^k_m)$ for $m \ge 1$, and $(w, w^k_0) \iff v(k) = \mathrm{true}$. This frame validates $\mathrm{wGrz}$ (`validOnFrame_logicWGrz_frameThm3`) and satisfies $w \models \beta''_{k+1} \iff v(k) = \mathrm{true}$ for all $k \in \mathbb{N}$ (`thm3_subst_equiv`).

## Source & Attribution

- **Title**: *Complexity of the variable-free fragments of non-normal modal logics (extended version)*
- **Authors**: A. Kudinov, M. Rybakov
- **Source**: https://arxiv.org/abs/2507.09136v1 (`arXiv:2507.09136v1`, `main-3-eng-ds-3-arXiv.tex`, submitted 2025-07-12)
- **Source Paper License**: CC0 1.0 Universal (`CC0 1.0`) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/; legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see Section 4(b) of CC0 1.0, https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2507_09136.lean` and `Papers/arxiv_2507_09136/*.lean`) and companion documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.

## Formalization Summary

- **Namespace**: `Papers.arxiv_2507_09136`
- **Axioms**: Complete formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no external axioms or `sorry`s are used.

## Mathematical Overview

This formalization covers all definitions, model-theoretic reductions, complexity upper bounds, and main theorems and corollaries of `arXiv:2507.09136v1`:

1. **Modal Systems and Variable-Restricted Fragments** ([`LogicsAndFragments.lean`](Papers/arxiv_2507_09136/LogicsAndFragments.lean)):
   - Defines classical propositional logic $\mathrm{Cl}$ (`logicCl`), substitution-closed modal logics (`IsSubstClosedLogic`), normal modal logics generated by axiom sets (`NormalGenerated`, `normalOfAxioms`), and the standard normal extensions $\mathrm{K}$, $\mathrm{K4}$, $\mathrm{GL}$, $\mathrm{GL.3}$, $\mathrm{Grz}$, $\mathrm{Grz.3}$, and weak Grzegorczyk logic $\mathrm{wGrz}$ (characterized by $\Box^+(\Box(p \to \Box p) \to p) \to p$).
   - Defines the 16 classical non-normal modal logics `nonNormalLogic spec` obtained from $\mathrm{E}$ by adjoining any subset of $\{\mathbf{am}, \mathbf{an}, \mathbf{a4}, \mathbf{ad}\}$, proves $\mathrm{EMCN} = \mathrm{K}$ (`logicEMCN_eq_logicK`), establishes the inclusions into $\mathrm{wGrz}$ (when $\mathbf{ad}$ is absent), $\mathrm{Grz}$, and $\mathrm{Grz.3}$, and proves non-local-tabularity of every logic $L \subseteq \mathrm{K}$ via the pairwise non-equivalent variable-free formulas $\{\Box^k \bot : k \in \mathbb{N}\}$ (`pairwise_not_equiv_box_iter_bot`).

2. **Kripke-Frame Substitution Reductions** ([`FrameReductions.lean`](Papers/arxiv_2507_09136/FrameReductions.lean)):
   - **Two-variable reduction into $\mathrm{Grz.3}$ (Theorem 1)**: constructs the two-variable substitution `subst1` and validates $\mathrm{Grz.3}$ on the relational Kripke frame $F = \langle \omega \cup \{\omega\}, \geqslant \rangle$ (`frameThm1`), proving $\varphi \in \mathrm{Cl} \iff \mathbf{s}\varphi \in L$ for every substitution-closed logic $\mathrm{Cl} \subseteq L \subseteq \mathrm{Grz.3}$ (`thm1_subst_equiv`).
   - **One-variable reduction into $\mathrm{GL.3}$ (Theorem 2)**: constructs the one-variable substitution `subst2` and validates $\mathrm{GL.3}$ on $F' = \langle \omega \cup \{\omega\}, > \rangle$ (`frameThm2`), proving $\varphi \in \mathrm{Cl} \iff \mathbf{s}'\varphi \in L$ for every $\mathrm{Cl} \subseteq L \subseteq \mathrm{GL.3}$ (`thm2_subst_equiv`).
   - **Variable-free reduction into $\mathrm{wGrz}$ (Theorem 3)**: constructs the variable-free substitution `subst3` and validates $\mathrm{wGrz}$ on the branched relational Kripke frame $F'' = \langle W, R \rangle$ (`frameThm3`), proving $\varphi \in \mathrm{Cl} \iff \mathbf{s}''\varphi \in L$ for every $\mathrm{Cl} \subseteq L \subseteq \mathrm{wGrz}$ (`thm3_subst_equiv`).
   - **One-variable reduction into $\mathrm{Grz}$**: constructs the Chagrov–Rybakov one-variable substitution `substGrz1` and validates $\mathrm{Grz}$ on `frameGrz1Var`, proving $\varphi \in \mathrm{Cl} \iff \mathbf{s}_{\mathrm{Grz}}\varphi \in L$ for every $\mathrm{Cl} \subseteq L \subseteq \mathrm{Grz}$ (`thmGrz1Var_subst_equiv`).

3. **Vardi's Small-Model Property and $\mathrm{coNP}$ / $\mathrm{NP}$ Upper Bounds** ([`VardiSmallModel.lean`](Papers/arxiv_2507_09136/VardiSmallModel.lean), [`WitnessGrid.lean`](Papers/arxiv_2507_09136/WitnessGrid.lean), [`VardiComplexity.lean`](Papers/arxiv_2507_09136/VardiComplexity.lean)):
   - Formalizes neighborhood-frame soundness for all 16 non-normal modal logics (`nbhdValidOnFrame_of_mem_nonNormalLogic`) and constructs canonical neighborhood filtrations of size at most $(3|\varphi| + 2)^2 + 1$ (`not_mem_implies_small_witness`), proving Vardi's (1989) quadratic finite-model characterization (`not_mem_nonNormalLogic_iff_exists_small_fin_frame`).
   - Encodes formulas and subformula-truth-table grids in binary (`encodeModalFormula`, `verifyGridWitnessBits`) and proves polynomial-time verifiability, establishing `nonNormalLogic_inCoNP` and `modalSatSet_nonNormalLogic_inNP` for all 16 non-normal modal logics.

4. **Main Complexity Theorems and Corollaries** ([`PolyTimeEncodings.lean`](Papers/arxiv_2507_09136/PolyTimeEncodings.lean), [`MainResults.lean`](Papers/arxiv_2507_09136/MainResults.lean)):
   - Reduces 3-SAT in polynomial time to classical propositional satisfiability (`polyTimeManyOneReducible_threeSAT_logicClSat`) and via `subst1`, `subst2`, `subst3`, and `substGrz1` into the two-variable, one-variable, and variable-free fragments, proving **Theorems 1–3**, the one-variable $\mathrm{Grz}$ hardness theorem, $\mathrm{NP}$-completeness of variable-free satisfiability for $\mathrm{E}, \mathrm{EM}, \mathrm{EN}, \mathrm{EMN}, \mathrm{E4}, \mathrm{EM4}, \mathrm{EN4}, \mathrm{EMN4}$, and $\mathrm{NP}$-completeness of one-variable and two-variable satisfiability for all 16 non-normal modal logics (including $\mathrm{ED}, \mathrm{EMD}, \mathrm{END}, \mathrm{EMND}, \mathrm{E4D}, \mathrm{EM4D}, \mathrm{EN4D}, \mathrm{EMN4D}$).

5. **Source Proof Discrepancies** ([`ErrataCounterexamples.lean`](Papers/arxiv_2507_09136/ErrataCounterexamples.lean), `## Formalization Notes`):
   - Documents minor typographical discrepancies in the proof constructions of Theorems 1–3 (none of which affect the theorem statements) together with compiling Kripke-frame counterexamples on genuine frames validating $\mathrm{Grz.3}$, $\mathrm{GL.3}$, and $\mathrm{wGrz}$.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2507_09136.lean`](Papers/arxiv_2507_09136/) | Public root module re-exporting all modules of the formalization |
| [`LogicsAndFragments.lean`](Papers/arxiv_2507_09136/LogicsAndFragments.lean) | Classical/normal/non-normal modal logics, axiom inclusions, fragments, non-local-tabularity |
| [`FrameReductions.lean`](Papers/arxiv_2507_09136/FrameReductions.lean) | Frame soundness and faithful substitutions into $\mathrm{Grz.3}$, $\mathrm{GL.3}$, $\mathrm{wGrz}$, and $\mathrm{Grz}$ |
| [`VardiSmallModel.lean`](Papers/arxiv_2507_09136/VardiSmallModel.lean) | Neighborhood semantics and Vardi's (1989) quadratic small-model theorem for the 16 logics |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2507_09136/ErrataCounterexamples.lean) | Compiling Kripke-frame counterexamples for literal proof slips in Theorems 1–3 |
| [`PolyTimeEncodings.lean`](Papers/arxiv_2507_09136/PolyTimeEncodings.lean) | Prefix-free formula encodings, polynomial-time substitutions, 3-SAT reduction, retractions |
| [`WitnessGrid.lean`](Papers/arxiv_2507_09136/WitnessGrid.lean) | Polynomial-time bit-string subformula and extended-grid decoders |
| [`VardiComplexity.lean`](Papers/arxiv_2507_09136/VardiComplexity.lean) | Polynomial-time witness verification and `InCoNP` / `InNP` upper bounds for the 16 logics |
| [`MainResults.lean`](Papers/arxiv_2507_09136/MainResults.lean) | Theorems 1–3, one-variable $\mathrm{Grz}$ hardness, and $\mathrm{NP}$/$\mathrm{coNP}$-completeness corollaries |

## Key Formalized Statements

| Source Result (`arXiv:2507.09136v1`) | Lean Declaration |
|:--- |:--- |
| $\mathrm{EMCN} = \mathrm{K}$ (p. 2) | `logicEMCN_eq_logicK` |
| Non-local-tabularity of $L \subseteq \mathrm{K}$ via $\{\Box^k \bot\}$ (p. 2) | `pairwise_not_equiv_box_iter_bot` |
| Theorem 1 ($\mathrm{NP}$-hardness of 2-var fragment for $\mathrm{Cl} \subseteq L \subseteq \mathrm{Grz.3}$) | `isNPHard_fragSatSet_of_subset_logicGrz3`, `isNPHard_fragmentSat_of_subset_logicGrz3` |
| Theorem 2 ($\mathrm{NP}$-hardness of 1-var fragment for $\mathrm{Cl} \subseteq L \subseteq \mathrm{GL.3}$) | `isNPHard_fragSatSet_of_subset_logicGL3`, `isNPHard_fragmentSat_of_subset_logicGL3` |
| Theorem 3 ($\mathrm{NP}$-hardness of var-free fragment for $\mathrm{Cl} \subseteq L \subseteq \mathrm{wGrz}$) | `isNPHard_varFreeSatSet_of_subset_logicWGrz`, `isNPHard_fragmentSat_zero_of_subset_logicWGrz` |
| 1-variable $\mathrm{NP}$-hardness for $\mathrm{Cl} \subseteq L \subseteq \mathrm{Grz}$ (p. 5) | `isNPHard_fragSatSet_of_subset_logicGrz`, `isNPHard_fragmentSat_of_subset_logicGrz` |
| Vardi's (1989) $\mathrm{coNP}$ / $\mathrm{NP}$ upper bounds for the 16 non-normal logics | `nonNormalLogic_inCoNP`, `modalSatSet_nonNormalLogic_inNP` |
| $\mathrm{NP}$-completeness of variable-free fragment for $\mathrm{E}, \mathrm{EM}, \mathrm{EN}, \mathrm{EMN}, \mathrm{E4}, \mathrm{EM4}, \mathrm{EN4}, \mathrm{EMN4}$ | `isNPComplete_varFreeSatSet_nonNormalLogic`, `isNPComplete_varFreeSatSet_logicE`, ..., `isNPComplete_varFreeSatSet_logicEMN4` |
| $\mathrm{NP}$-completeness of 1-variable and 2-variable fragments for all 16 non-normal logics ($\mathrm{ED}, \dots, \mathrm{EMN4D}$) | `isNPComplete_fragSatSet_one_nonNormalLogic`, `isNPComplete_fragSatSet_two_nonNormalLogic`, `isNPComplete_fragSatSet_one_logicED`, ..., `isNPComplete_fragSatSet_one_logicEMN4D` |
