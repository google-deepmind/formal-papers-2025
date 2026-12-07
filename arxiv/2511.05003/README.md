# Formalization of `arXiv:2511.05003v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source paper: Ruifen Ma, Yanjing Sun, and Xiaofei Qi, *"Several kinds of Gaussian quantum channels
related to Einstein-Podolsky-Rosen steering"*, `arXiv:2511.05003v2` (*Physical Review A* 113,
042422 (2026)).

All mathematical counterexamples and repaired characterizations below are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv-2511.05003/Errata.lean`
and `Papers/arxiv-2511.05003/Superchannels.lean`.

---

### 1. Theorem 8 (Eq. (11), `Several-kinds-of-Gaussian-quantum-channels-related-to-Einstein-Podolsky-Rosen-steering.tex:660–669`, and Appendix Proof `:945–983`)

- **Source statement (`arXiv:2511.05003v2`)**: Theorem 8 states that an $(m+n)$-mode Gaussian
  channel $\phi = \phi(K, M, \mathbf{d}) \in \mathcal{GC}^{(m,n)}$ belongs to
  $\mathcal{GC}^{(m,n)}_{\mathcal{MUS}(A \to B)}$ if and only if
  $$\mathbf{w}^{\dagger} M \mathbf{w} +
    |\mathbf{w}^{\dagger} K(0_{2m} \oplus \Omega_n) K^{\mathrm{T}} \mathbf{w}| \ge
    |\mathbf{w}^{\dagger}(0_{2m} \oplus \Omega_n)\mathbf{w}| \qquad
    \forall \mathbf{w} \in \mathbb{C}^{2(m+n)}.$$
  In the Appendix proof of Theorem 8, the necessity step replaces
  $\inf_{\rho \in \mathcal{GS}^{(m,n)}_{\mathcal{US}(A \to B)}} \mathbf{w}^{\dagger} \Gamma_\rho \mathbf{w}$
  by $|\mathbf{w}^{\dagger}(0_{2m} \oplus \Omega_n)\mathbf{w}|$, omitting the full physical
  Heisenberg–Robertson uncertainty constraint $\Gamma_\rho + i(\Omega_m \oplus \Omega_n) \ge 0$ of
  $\rho \in \mathcal{GS}^{(m,n)}$.
- **Counterexample (`erratumChannel1`, `erratumChannel1_mem_maxUnsteerableAB`, `erratumChannel1_not_eq_N51`, `erratumChannel1MN_not_eq_N51`, `theorem_8_literal_false`)**:
  On $(1+1)$ modes ($m = n = 1$), consider the Gaussian channel $\phi(K, M, 0)$ with
  $$K = \begin{pmatrix} 0_2 & 0_2 \\ I_2 & 0_2 \end{pmatrix}, \qquad
    M = \begin{pmatrix} I_2 & 0_2 \\ 0_2 & 0_2 \end{pmatrix}.$$
  Since $K(\Omega_1 \oplus \Omega_1)K^{\mathrm{T}} = 0_2 \oplus \Omega_1$, one has
  $M + i(\Omega_1 \oplus \Omega_1) - i K(\Omega_1 \oplus \Omega_1)K^{\mathrm{T}} =
  (I_2 + i\Omega_1) \oplus 0_2 \ge 0$, so $\phi \in \mathcal{GC}^{(1,1)}$. Moreover, for every
  $\rho \in \mathcal{GS}^{(1,1)}$,
  $(K\Gamma_\rho K^{\mathrm{T}} + M) + (0_2 \oplus i\Omega_1) =
  (I_2 \oplus 0_2) + K(\Gamma_\rho + i(\Omega_1 \oplus \Omega_1))K^{\mathrm{T}} \ge 0$,
  so $\phi \in \mathcal{GC}^{(1,1)}_{\mathcal{SA}(A \to B)} \subseteq
  \mathcal{GC}^{(1,1)}_{\mathcal{MUS}(A \to B)}$. However, $K(0_2 \oplus \Omega_1)K^{\mathrm{T}} = 0_4$,
  and at $\mathbf{w} = (0, 0, 1, i)^{\mathrm{T}} \in \mathbb{C}^4$,
  $\mathbf{w}^{\dagger} M \mathbf{w} + |\mathbf{w}^{\dagger} K(0_2 \oplus \Omega_1)K^{\mathrm{T}}\mathbf{w}| = 0 < 2 =
  |\mathbf{w}^{\dagger}(0_2 \oplus \Omega_1)\mathbf{w}|$. The generalized family
  `erratumChannel1MN` extends this refutation (`theorem_8_literal_false`) to all $m \ge 1, n \ge 1$.
- **Adjusted formulation (`sInf_quadForm_unsteerableAB`, `theorem_8_sufficient`, `theorem_8_iff_repaired`)**:
  Eq. (11) holds as a sufficient condition for all $m, n \ge 0$ (so Theorem 9(2) remains valid as
  stated). Because
  $$\inf_{\rho \in \mathcal{GS}^{(m,n)}_{\mathcal{US}(A \to B)}}
    \mathrm{Re}(\mathbf{u}^{\dagger}\Gamma_\rho\mathbf{u}) =
    \max\big(|\mathbf{u}^{\dagger}(\Omega_m \oplus \Omega_n)\mathbf{u}|,\
      |\mathbf{u}^{\dagger}(0_{2m} \oplus \Omega_n)\mathbf{u}|\big),$$
  the exact necessary and sufficient condition for $\phi \in \mathcal{GC}^{(m,n)}_{\mathcal{MUS}(A \to B)}$ is
  $$\mathrm{Re}(\mathbf{w}^{\dagger} M \mathbf{w}) +
    \max\big(|\mathbf{w}^{\dagger} K(\Omega_m \oplus \Omega_n)K^{\mathrm{T}}\mathbf{w}|,\
      |\mathbf{w}^{\dagger} K(0_{2m} \oplus \Omega_n)K^{\mathrm{T}}\mathbf{w}|\big) \ge
    |\mathbf{w}^{\dagger}(0_{2m} \oplus \Omega_n)\mathbf{w}|
    \qquad \forall \mathbf{w} \in \mathbb{C}^{2(m+n)}.$$

---

### 2. Section II.A, Eq. (2) (`Several-kinds-of-Gaussian-quantum-channels-related-to-Einstein-Podolsky-Rosen-steering.tex:204–213`)

- **Source statement (`arXiv:2511.05003v2`)**: Section II.A displays the $(1+1)$-mode standard-form
  covariance matrix
  $$\Gamma = \begin{pmatrix} a & 0 & c & 0 \\ 0 & a & 0 & d \\
    c & 0 & b & 0 \\ 0 & d & 0 & b \end{pmatrix}$$
  with parameter conditions $a, b \ge 1$, $ab - c^2 \ge 1$, and $ab - d^2 \ge 1$.
- **Counterexample (`stdBipartiteCov_counterexample`)**: Those four inequalities are necessary for
  $\Gamma + i(\Omega_1 \oplus \Omega_1) \ge 0$, but not sufficient: at
  $(a, b, c, d) = (2, 2, \tfrac{5}{3}, \tfrac{5}{3})$, one has $a = b = 2 \ge 1$ and
  $ab - c^2 = ab - d^2 = \tfrac{11}{9} \ge 1$, yet at $\mathbf{w} = (1, i, -1, -i)^{\mathrm{T}}$
  one obtains $\mathrm{Re}(\mathbf{w}^{\dagger}\Gamma\mathbf{w}) = \tfrac{4}{3} < 4 =
  |\mathbf{w}^{\dagger}(\Omega_1 \oplus \Omega_1)\mathbf{w}|$, so
  $\Gamma + i(\Omega_1 \oplus \Omega_1) \not\ge 0$.
- **Adjusted formulation (`stdBipartiteCov_uncertainty_iff`)**: $\Gamma + i(\Omega_1 \oplus \Omega_1) \ge 0$
  holds if and only if $a \ge 1$, $b \ge 1$, $ab - c^2 \ge 1$, $ab - d^2 \ge 1$, and the
  Simon–Mukunda–Dutta symplectic invariant satisfies
  $$(ab - c^2)(ab - d^2) - a^2 - b^2 - 2cd + 1 \ge 0.$$
  (Note that Example 5 in Section III holds for every $(1+1)$-mode Gaussian state
  $\rho \in \mathcal{GS}^{(1,1)}$ without restricting to Eq. (2); see `example5_steeringAnnihilatingAB`.)

---

### 3. Theorem 7, Condition (2) (`Several-kinds-of-Gaussian-quantum-channels-related-to-Einstein-Podolsky-Rosen-steering.tex:538–559`, and Appendix Proof `:823–942`)

- **Source statement (`arXiv:2511.05003v2`)**: Prior to Theorem 7, $\rho_\phi =
  (\phi \otimes I_H)(|\psi_r\rangle\langle\psi_r|)$ is introduced for a squeezing parameter
  $r \in \mathbb{R}$, and Condition (2) of Theorem 7 writes
  $\rho_\phi \in \mathcal{GS}^{(N,N)}_{\mathcal{US}(A \to B)}$ or
  $\rho_\phi \in \mathcal{GS}^{(N,N)}_{\mathcal{US}(B \to A)}$ without quantifying $r$, whereas the
  Appendix proof of $(2) \Rightarrow (3)$ takes the limit $r \to \infty$.
- **Counterexample (`erratumChannel3`, `erratumChannel3_choiSqueezed_isUnsteerableBA`, `erratumChannel3_not_isSteeringBreaking`, `theorem_7_fixed_r_false`)**:
  For every single fixed $r \in \mathbb{R}$, the single-mode Gaussian channel
  $\phi_r = \phi\big(I_2,\ (1 - \tfrac{1}{2\cosh 2r})I_2,\ 0\big) \in \mathcal{GC}^{(1)}$ satisfies
  $\rho_{\phi_r, r} \in \mathcal{GS}^{(1,1)}_{\mathcal{US}(B \to A)}$ (since the Schur complement on
  subsystem $A$ equals $(1 + \tfrac{1}{2\cosh 2r})I_2 \ge I_2$), yet fails Condition (3)
  ($1 - \tfrac{1}{2\cosh 2r} < 1$) and is not steering-breaking ($\phi_r \notin \mathcal{GC}^{(1)}_{\mathcal{SB}}$).
- **Adjusted formulation (`theorem_7`, `isSteeringBreakingAB_iff`, `isSteeringBreakingBA_iff`)**:
  Quantifying universally over $r \in \mathbb{R}$ in Condition (2) — i.e.,
  $(\forall r \in \mathbb{R},\ \rho_{\phi, r} \in \mathcal{GS}^{(N,N)}_{\mathcal{US}(A \to B)}) \lor
  (\forall r \in \mathbb{R},\ \rho_{\phi, r} \in \mathcal{GS}^{(N,N)}_{\mathcal{US}(B \to A)})$
  (or equivalently $\forall r \in \mathbb{R},\ \rho_{\phi, r} \in
  \mathcal{GS}^{(N,N)}_{\mathcal{US}(A \to B)} \cup \mathcal{GS}^{(N,N)}_{\mathcal{US}(B \to A)}$)
  — makes $(1) \Leftrightarrow (2) \Leftrightarrow (3)$ hold unconditionally for all $N \ge 0$.

## Source & Attribution

- **Title**: *Several kinds of Gaussian quantum channels related to Einstein-Podolsky-Rosen steering*
- **Author(s)**: Ruifen Ma, Yanjing Sun, Xiaofei Qi
- **Copyright**: Copyright © 2026 Ruifen Ma, Yanjing Sun, Xiaofei Qi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.05003 (`arXiv:2511.05003v2`); Physical Review A,113,042422(2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Foundations

All mathematical definitions, constructions, propositions, theorems, examples, and counterexamples
from the source archive (`arXiv:2511.05003v2`) are formalized under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, using the paper-independent
bosonic phase-space formalism in:

- `PaperLib/InformationTheory/QuantumChannel/GaussianState.lean` — canonical symplectic matrix
  $\Omega_\mu$, time-reversal matrix $\Sigma_\mu$, Gaussian characteristic functions, bosonic
  Gaussian states `GaussianState μ`, product states, swaps, and two-mode squeezed states
  `GaussianState.twoModeSqueezed`.
- `PaperLib/InformationTheory/QuantumChannel/SymplecticInfimum.lean` — symplectic complement
  projection and the Palma–Mari–Giovannetti–Holevo quadratic-form infimum `GaussianState.sInf_quadForm`.
- `PaperLib/InformationTheory/QuantumChannel/GaussianChannel.lean` — bosonic Gaussian channels
  `GaussianChannel μ` (completely positive linear/noise/displacement representation, attenuators,
  constant channels, tensor products, faithful action extensionality) and Xu's bosonic Gaussian
  superchannels `GaussianSuperchannel μ` with pre/post-channel factorization (`apply_eq_comp`).

Three mathematical discrepancies present in `arXiv:2511.05003v2` (the `max` term in Theorem 8,
the Simon–Mukunda–Dutta symplectic invariant omitted from Section II.A Eq. (2), and the unquantified
squeezing parameter $r$ in Theorem 7(2)) are documented with genuine-carrier counterexamples and
sharp amended statements in [Formalization Notes](#formalization-notes) and formalized in
`Papers/arxiv-2511.05003/Errata.lean`.

---

## Module Map

| File | Contents | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2511.05003.lean` | Root paper export | Imports all seven paper modules |
| `Papers/arxiv-2511.05003/SteeringDefs.lean` | Sections II, III, IV definitions | `partSympAB`, `partSympBA`, `stdBipartiteCov`, `IsUnsteerableAB`, `IsUnsteerableBA`, `IsUnsteerableChannelAB`, `IsMaxUnsteerableChannelAB`, `IsSteeringAnnihilating`, `IsSteeringBreaking`, `choiSqueezedState`, `IsUnsteerableSuperchannelAB`, `IsMaxUnsteerableSuperchannelAB` |
| `Papers/arxiv-2511.05003/UnsteerableInfimum.lean` | Symplectic infimum over $\mathcal{GS}_{\mathcal{US}}$ | `le_max_quadForm_of_unsteerableAB`, `exists_quadForm_lt_add_of_unsteerableAB`, `sInf_quadForm_unsteerableAB`, `sInf_quadForm_unsteerableBA` |
| `Papers/arxiv-2511.05003/SteeringAnnihilating.lean` | Theorem 4, Example 5, Theorem 6 | `theorem_4`, `example5Channel`, `example5_steeringAnnihilatingAB`, `example5_not_cond1`, `example5_cond2`, `theorem4_not_necessary`, `theorem_6` |
| `Papers/arxiv-2511.05003/SteeringBreaking.lean` | Proposition 3, Theorem 7 | `proposition_3`, `theorem_7`, `isSteeringBreaking_iff`, `isSteeringBreaking_iff_pointwise` |
| `Papers/arxiv-2511.05003/SteeringClassRelations.lean` | Section III & Figure 1 separations | `steeringAnnihilating_ssubset_maxUnsteerable`, `comp_mem_steeringAnnihilating_inter_steeringBreaking`, `const_mem_steeringBreaking`, `steeringBreaking_not_subset_steeringAnnihilating`, `steeringBreaking_not_subset_maxUnsteerable`, `attenuatorTensorId_mem_SA_not_SB`, `steeringAnnihilating_not_subset_steeringBreaking`, `figure1_all_six_regions_nonempty` |
| `Papers/arxiv-2511.05003/Superchannels.lean` | Theorem 8, Theorem 9, Sec. IV separation | `theorem_8_sufficient`, `theorem_8_iff_repaired`, `theorem_9`, `theorem_9_converse_counterexample`, `theorem_9_converse_both_false`, `theorem_9_us_nontrivial_witness`, `section4ExampleSuperchannel`, `theorem_section4_separation`, `maxUnsteerableABSuperchannels_ne_unsteerableABSuperchannels` |
| `Papers/arxiv-2511.05003/Errata.lean` | Formalization notes counterexamples & adjusted formulations | `erratumChannel1`, `erratumChannel1MN`, `theorem_8_literal_false`, `unsteerableABChannels_ssubset_maxUnsteerableABChannels`, `stdBipartiteCov_counterexample`, `stdBipartiteCov_uncertainty_iff`, `erratumChannel3`, `theorem_7_fixed_r_false` |
| `## Formalization Notes` | Formalization notes & adjusted formulations | 3 verified discrepancies and amended statements |

---

## Theorem & Claim Correspondence

| Source Reference (`arXiv:2511.05003v2`) | Lean Declaration(s) (`Papers.arxiv_2511_05003`) | Notes |
|:--- |:--- |:--- |
| Section II.A, Eq. (2) | `stdBipartiteCov`, `stdBipartiteCov_counterexample`, `stdBipartiteCov_uncertainty_iff` | Counterexample + sharp SMD repair (`## Formalization Notes` §2) |
| Section II.B, Eq. (3) | `IsUnsteerableAB`, `IsUnsteerableBA`, `isUnsteerableAB_iff_quadForm`, `isUnsteerableAB_iff_posSemidef_pm` | Full equivalence between LMI and $\pm i$ forms |
| Section II.C, Eq. (6) & strict inclusion | `IsUnsteerableChannelAB`, `IsMaxUnsteerableChannelAB`, `id_isUnsteerableChannelAB`, `IsUnsteerableChannelAB.to_maxUnsteerableChannelAB`, `unsteerableABChannels_ssubset_maxUnsteerableABChannels` | Faithful definitions and strict subset separation for all $m, n \ge 1$ |
| Section III, Definitions 1–2 | `IsSteeringAnnihilating`, `IsSteeringBreaking`, `steeringAnnihilatingChannels`, `steeringBreakingChannels`, `isSteeringBreaking_iff_pointwise` | Exact directional unions + pointwise Definition 2 equivalence |
| Section III, Proposition 3 | `proposition_3`, `IsSteeringAnnihilating.comp_right`, `IsSteeringBreaking.comp_right`, `IsSteeringBreaking.comp_left` | Full composition closure |
| Section III, Theorem 4 | `theorem_4`, `theorem_4_ab`, `theorem_4_ba` | Sufficient matrix inequalities |
| Section III, Example 5 & non-necessity | `example5Channel`, `example5_steeringAnnihilatingAB`, `example5_not_cond1`, `example5_cond2`, `theorem4_not_necessary` | General $(1+1)$ state proof + non-necessity witness |
| Section III, Theorem 6 | `theorem_6`, `isSteeringAnnihilatingAB_iff_quadForm`, `isSteeringAnnihilatingBA_iff_quadForm` | Necessary & sufficient via PMGH infimum |
| Section III, Theorem 7 | `theorem_7`, `isSteeringBreakingAB_iff`, `isSteeringBreakingBA_iff`, `erratumChannel3`, `theorem_7_fixed_r_false` | Repaired with $\forall r \in \mathbb{R}$ (`## Formalization Notes` §3) |
| Section III & Figure 1 inclusions | `steeringAnnihilating_ssubset_maxUnsteerable`, `comp_mem_steeringAnnihilating_inter_steeringBreaking`, `const_mem_steeringBreaking`, `steeringBreaking_not_subset_maxUnsteerable`, `attenuatorTensorId_mem_SA_not_SB`, `steeringAnnihilating_not_subset_steeringBreaking`, `figure1_all_six_regions_nonempty` | All six Figure 1 regions proved nonempty for all $m, n \ge 1$ |
| Section IV, Theorem 8 | `theorem_8_sufficient`, `theorem_8_iff_repaired`, `erratumChannel1_not_eq_N51`, `erratumChannel1MN_not_eq_N51`, `theorem_8_literal_false` | Eq. (11) sufficiency + `max` repair + general $(m, n)$ disproof (`## Formalization Notes` §1) |
| Section IV, Theorem 9 | `theorem_9`, `theorem_9_mus_of_comp`, `theorem_9_mus_of_matrix`, `theorem_9_us_of_comp`, `theorem_9_us_of_matrix`, `theorem_9_us_nontrivial_witness` | All four sufficient conditions + non-identity witness |
| Section IV, converse failure & separation example | `theorem_9_converse_counterexample`, `theorem_9_converse_both_false`, `section4ExampleSuperchannel`, `theorem_section4_separation`, `maxUnsteerableABSuperchannels_ne_unsteerableABSuperchannels` | Refutes both Theorem 9(1) & 9(2) converses; explicit $4 \times 4$ separation proof |
