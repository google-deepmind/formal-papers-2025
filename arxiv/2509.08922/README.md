# On planar harmonic functions with identical Jacobians (`arXiv:2509.08922`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file records two minor literal-wording discrepancies found in the Section 1 background statements quoted from Graf–Nikitin in `Nikitin.tex` (`arXiv:2509.08922`). Section 2 — including the main theorem (`Теорема`), its proof, and the special case $J = 1 - |v|^2$ — is completely sound and formalized without modification.

### 1. Literal backward wording of `Теорема Б` (`Nikitin.tex:60-61`, `arXiv:2509.08922`)

- **Compiled statement**: For a sense-preserving harmonic function $f_0 = h_0 + \overline{g_0}$ on $\mathbb{D}$ with analytic dilatation $\omega_0 = g_0'/h_0'$ and second-type Jacobian $J_0$, the literal text states that a harmonic function $f$ on $\mathbb{D}$ has Jacobian $J_0$ *if and only if* its analytic dilatation has the form $\omega = T \circ \omega_0$ for a Möbius automorphism $T$ of $\mathbb{D}$.
- **Mathematical note**: The forward implication ($J_f = J_0 \implies \omega_f = T \circ \omega_0$) is true and is the only direction used in the proof of the main theorem (`Nikitin.tex:147`). However, the literal backward implication fails for a given function $f$, because scaling $f_0$ by any positive real constant $c \neq 1$ preserves the analytic dilatation ($\omega_{c f_0} = \omega_0 = \mathrm{id} \circ \omega_0$) while multiplying the Jacobian by $c^2$. What holds as an equivalence is that a holomorphic map $\omega : \mathbb{D} \to \mathbb{D}$ is the analytic dilatation of *some* sense-preserving harmonic function on $\mathbb{D}$ with Jacobian $J_0$ if and only if $\omega = T \circ \omega_0$ for a Möbius automorphism $T$ of $\mathbb{D}$ (which matches the informal description at `Nikitin.tex:57`).
- **Formal counterexample (standard Lean axioms)**: `Papers.arxiv_2509_08922.theoremB_literal_converse_counterexample` constructs $f_0(z) = z + \frac{1}{2}\overline{z^2}$ (sense-preserving harmonic on $\mathbb{D}$ with second-type Jacobian $J_0(z) = 1 - |z|^2$ and dilatation $\omega_0(z) = z$) and $f = 2 f_0$, showing that $f$ is sense-preserving harmonic on $\mathbb{D}$ with $\omega_f = \mathrm{id} \circ \omega_0$, yet $J_f(0) = 4 \neq 1 = J_0(0)$.
- **Formal forward theorem and adjusted formulation**:
  - `Papers.arxiv_2509_08922.theoremB_forward` proves the forward implication used in Section 2.
  - `Papers.arxiv_2509_08922.theoremB_dilatation_iff` proves the sharp characterization of the set of realizable analytic dilatations for the Jacobian $J_0$.

### 2. Fixed dilatation modulus in `Теорема В`, part 2 (`Nikitin.tex:71`, `arXiv:2509.08922`)

- **Compiled statement**: For a sense-preserving harmonic function $f$ on $\mathbb{D}$ with first-type Jacobian, part 2 states that the set of all sense-preserving harmonic functions on $\mathbb{D}$ with the same Jacobian is exhausted by functions of the form
  $$\hat{f}(z) = e^{i\alpha} h(z) + e^{i\beta} a\,\overline{h(z)} + b \qquad (\alpha, \beta \in \mathbb{R},\; b \in \mathbb{C}),$$
  where $h$ is the holomorphic part of $f$ and $a = f_{\bar z}(0) / f_z(0)$ is fixed.
- **Mathematical note**: Because $J(h + c\,\overline{h}) = (1 - |c|^2)|h'|^2$, rescaling $h$ by $\sqrt{(1 - |a|^2)/(1 - |c|^2)}$ and changing the constant dilatation from $a$ to any $c \in \mathbb{D}$ with $|c| \neq |a|$ produces another sense-preserving harmonic function on $\mathbb{D}$ with the exact same Jacobian $J$. Keeping $|a|$ fixed captures only the subset of solutions with $|\omega_{\hat f}| = |a|$.
- **Formal counterexample (standard Lean axioms)**: `Papers.arxiv_2509_08922.theoremC_part2_counterexample` takes $f(z) = z$ (which has first-type Jacobian $J \equiv 1$, holomorphic part $h(z) = z$, and $a = 0$) and $\hat{f}(z) = \frac{2}{\sqrt{3}} z + \frac{1}{\sqrt{3}}\bar z$, showing that $\hat{f}$ is sense-preserving harmonic on $\mathbb{D}$ with $J_{\hat f} \equiv 1$, yet cannot be written as $e^{i\alpha} z + e^{i\beta} \cdot 0 \cdot \bar z + b$ for any $\alpha, \beta \in \mathbb{R}$ and $b \in \mathbb{C}$.
- **Formalization**: `Papers.arxiv_2509_08922.theoremC_part2_sharp` proves that for $f(z) = h(z) + a\,\overline{h(z)} + b$ ($|a| < 1$, $h$ locally univalent holomorphic on $\mathbb{D}$), a sense-preserving harmonic function $\hat{f}$ on $\mathbb{D}$ has the same Jacobian as $f$ if and only if there exist $\alpha \in \mathbb{R}$, $c \in \mathbb{D}$, and $b' \in \mathbb{C}$ such that
  $$\hat{f}(z) = \sqrt{\frac{1 - |a|^2}{1 - |c|^2}}\bigl(e^{i\alpha} h(z) + c\,\overline{h(z)}\bigr) + b'.$$
  Furthermore, `Papers.arxiv_2509_08922.mainTheorem_firstType` shows that this exact set of solutions coincides with the four-parameter family $\mathcal{J}$ of equations `(2)`–`(3)`.

## Source & Attribution

- **Title**: *On planar harmonic functions with identical Jacobians*
- **Author(s)**: Ivan Nikitin
- **Copyright**: Copyright © 2025 Ivan Nikitin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.08922 (`arXiv:2509.08922v1`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Ivan Nikitin's paper *On planar harmonic functions with identical Jacobians* (`Nikitin.tex`, written in Russian with English title, annotation, and keywords).

Every declaration lives in `namespace Papers.arxiv_2509_08922` and is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars and no open-conjecture assumptions.

The paper studies sense-preserving planar harmonic mappings $f = h + \overline{g}$ on the open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ with Jacobian $J = |h'|^2 - |g'|^2 > 0$ and analytic dilatation $\omega = g' / h'$. Given a representative $f$ whose Jacobian $J$ is of the *second type* (i.e., $\ln J$ is not harmonic on $\mathbb{D}$, equivalently $\omega$ is non-constant), the main theorem characterizes the complete set of sense-preserving harmonic functions on $\mathbb{D}$ having the same Jacobian $J$ as the four-parameter family
$$F = \frac{e^{i\alpha}}{\sqrt{1 - |z_0|^2}}\bigl(h + \overline{z_0}\,g\bigr) + \frac{e^{i\beta}}{\sqrt{1 - |z_0|^2}}\,\overline{\bigl(g + z_0\,h\bigr)} + C = A_{\alpha,\beta,z_0} \circ R_{\alpha,\beta}[f],$$
for $\alpha, \beta \in \mathbb{R}$, $z_0 \in \mathbb{D}$, and $C \in \mathbb{C}$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2509_08922.lean` | Public umbrella exporting all five submodules. |
| `Papers/arxiv_2509_08922/Defs.lean` | Mixed Wirtinger derivative $f_{z\bar z}$, auxiliary functions $R$ and $Q$, first- and second-type Jacobians, Möbius automorphisms of $\mathbb{D}$, phase rotations $R_{\alpha,\beta}$, affine shears $A_{\alpha,\beta,z_0}$, and the family $\mathcal{J}$ (equations `(2)` and `(3)`). |
| `Papers/arxiv_2509_08922/SchwarzianUniqueness.lean` | Schwarzian derivative equality $S[f,z] = S[g,z] \iff g = L \circ f$ (`Nikitin.tex:33`), Poincaré-metric rigidity for Möbius maps, and constancy of $\omega$ for entire sense-preserving harmonic mappings (`Nikitin.tex:74`). |
| `Papers/arxiv_2509_08922/WirtingerLaplacian.lean` | Equivalence $f_{z\bar z} = \frac{1}{4}\Delta f$ and harmonicity, identity `(1)` ($(-\ln J)_{z\bar z} = |\omega'|^2 / (1 - |\omega|^2)^2$), harmonicity of $\ln J \iff \omega$ constant, harmonicity of $R$, and $Q = 2 S[\omega, z]$. |
| `Papers/arxiv_2509_08922/BackgroundTheorems.lean` | Section 1 background theorems quoted from Graf–Nikitin: `Теорема А`, `Теорема Б`, `Теорема В`, the entire-plane remark, plus counterexamples and adjusted formulations for two minor literal-wording discrepancies in Section 1. |
| `Papers/arxiv_2509_08922/MainTheorem.lean` | Section 2 special case $J = 1 - |v|^2$, equations `(4)`–`(5)`, the main theorem (`Теорема`) and its non-vacuity witness, and the compatibility of $\mathcal{J}$ with first-type Jacobians. |

## Paper-to-Lean Correspondence

Original manuscript labels in `Nikitin.tex` (Russian) are mapped 1:1 to English Lean identifiers in `namespace Papers.arxiv_2509_08922`:

| Paper label (`Nikitin.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1, Laplacian $f_{z\bar z} \equiv 0$ (`:25–27`) | `wirtingerMixedDeriv_eq_quarter_laplacian`, `harmonicOnNhd_iff_wirtingerMixedDeriv_eq_zero` | Links Wirtinger calculus to `InnerProductSpace.HarmonicOnNhd`. |
| Section 1, Schwarzian equality (`:29–33`) | `schwarzian_eqOn_iff_exists_mobius` | $S[f,z] = S[g,z] \iff g = L \circ f$ for non-degenerate Möbius $L$. |
| `Теорема А` & eq. `(1)` (`\label{ln_main}`, `:39–51`) | `negLogDerivZZBar_complexJacobian`, `theoremA_iff_exists_dilatation`, `theoremA_dichotomy` | Necessary and sufficient condition $(-\ln J)_{z\bar z} = |\omega'|^2(1 - |\omega|^2)^{-2}$ and first/second-type dichotomy with $R$ and $Q = 2 S[\omega, z]$. |
| First- / second-type Jacobians (`:55`) | `IsFirstTypeJacobian`, `IsSecondTypeJacobian`, `HasFirstTypeJacobian`, `HasSecondTypeJacobian` | Definitions matching cases 1 and 2 of `Теорема А`. |
| `Теорема Б` (`:60–61`) | `theoremB_forward`, `theoremB_dilatation_iff`, `theoremB_literal_converse_counterexample` | Forward implication used in Section 2; sharp iff characterization of dilatations (see `## Formalization Notes`). |
| `Теорема В`, part 1 (`:68–69`) | `theoremC_part1` | Characterization $f = h + a\overline{h} + b$ of first-type harmonic functions. |
| `Теорема В`, part 2 (`:71`) | `theoremC_part2_sharp`, `theoremC_part2_counterexample`, `mainTheorem_firstType` | Counterexample to fixed-$a$ wording and adjusted formulation (see `## Formalization Notes`). |
| Entire-plane remark (`:74`) | `entire_sensePreserving_harmonic_const_dilatation`, `entire_sensePreserving_harmonic_hasFirstTypeJacobian` | Sense-preserving harmonic functions on $\mathbb{C}$ have constant dilatation and first-type Jacobian. |
| Section 2 special case $J = 1 - |v|^2$ (`:82–101`) | `specialCase_canonical_witness`, `specialCase_auxHarmonicR_harmonic`, `specialCase_auxSchwarzianQ_eq`, `specialCase_family_iff` | Full characterization of the model family $f_{\alpha,\beta,z_0,C}$. |
| Equations `(2)` and `(3)` (`\label{main}`, `:113–123`) | `jacobianFamilyMember`, `phaseRotate`, `affineShear`, `jacobianFamilyMember_eq_affineShear_comp_phaseRotate`, `jacobianFamily` | Explicit formula and factored composition $A_{\alpha,\beta,z_0} \circ R_{\alpha,\beta}[f]$. |
| `Теорема` (Main Theorem) & eqs. `(4)`–`(5)` (`\label{H}`, `:129–169`) | `norm_sq_holomorphic_deriv_eq`, `norm_antiholomorphic_deriv_eq`, `mainTheorem_part1`, `mainTheorem_part2`, `mainTheorem_part3`, `mainTheorem`, `mainTheorem_nonvacuity` | Parts 1, 2, 3 proved following the paper's proof verbatim, plus non-vacuity via $f(z) = z + \frac{1}{2}\overline{z^2}$. |

## Formalization Context

Nikitin's Section 2 main theorem (`Теорема`) and its proof are completely sound and formalized without modification. Two minor literal-wording discrepancies occur in the quoted Section 1 background theorems (`Теорема Б` at `Nikitin.tex:60-61` and `Теорема В` part 2 at `Nikitin.tex:71`); both are documented collegially with formal counterexamples and adjusted formulations in `## Formalization Notes`.
