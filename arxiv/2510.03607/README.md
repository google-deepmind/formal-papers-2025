# Formalization of `arXiv:2510.03607`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tobi David Olabiyi, *Multiplication Operator Semigroups on Banach lattice
valued continuous function spaces* (`arXiv:2510.03607`), carried out strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Truthful Scope Disclosure**: All definitions, the characterization of closed/dense/bounded/invertible
multiplication operators (Definition 1, Proposition 2 (i)–(iv)), the remarks and theory of strongly and
uniformly continuous multiplication semigroups induced by an SOT-continuous central generator
$\phi : \Omega \to \mathcal{Z}(E)_{\mathbf{s}}$ (Remark 3, Definition 4, Proposition 5 (i)–(ii)),
and all concrete examples (Section 5 (i)–(iv)) are formalized unconditionally under standard Lean
axioms. In contrast, the converse characterization claims Lemma 1 (`main.tex:433-442`) and Theorem 1
(`main.tex:204-223`) do not hold under the paper's standing and local hypotheses because pointwise
exponential norm continuity at each $x \in \Omega$ does not imply uniform differentiability on
compact sets or SOT-continuity of the pointwise generator $\phi$; both statements are formally
refuted under standard Lean axioms (`Papers.arxiv_2510_03607.lem_msg2_disproof`,
`Papers.arxiv_2510_03607.thm1_disproof`) alongside a non-vacuity proof of the standing hypotheses
(`Papers.arxiv_2510_03607.exists_standing_hypotheses_inhabited`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Tobi David Olabiyi,
*Multiplication Operator Semigroups on Banach lattice valued continuous function spaces*
(`arXiv:2510.03607`, compiled source `main.tex`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Summary

- **Refuted characterization results (Lemma 1, Theorem 1)**: In Section 4 (`main.tex:433-464`) and
  Theorem 1 (`main.tex:204-223`, proved at `main.tex:469`), the converse characterization asserting
  that every multiplication $C_0$-semigroup $\mathcal{T}(t)s(x) = m_t(x)s(x)$ on
  $C_0(\Omega, E)$ with uniformly continuous pointwise semigroups $T_x(t) = m_t(x)$ arises from a
  (globally) SOT-continuous map $\phi : \Omega \to \mathcal{Z}(E)_{\mathbf{s}}$ via
  $m_t(x) = e^{t\phi(x)}$ does not hold in full generality under the stated hypotheses. Both
  statements have counterexamples formalized in `Papers/arxiv_2510_03607/CharacterizationErrata.lean`.
- **Sound forward theory and examples (Section 2, Section 3, Section 5)**: All definitions and
  results starting from a given SOT-continuous $\phi : \Omega \to \mathcal{Z}(E)_{\mathbf{s}}$
  — namely Definition 1, Proposition 2 (i)–(iv), Remark 3, Definition 4, Proposition 5 (i)–(ii), and
  Section 5 (i)–(iv) — hold unconditionally as stated and are formalized in full.

---

### 1. Refutation of Lemma 1 and Theorem 1

- **Source locations**:
  - Lemma 1: `main.tex:433-442`, proof at `main.tex:444-465`
    (`arXiv:2510.03607`).
  - Theorem 1: `main.tex:204-223`, proof at `main.tex:469`
    (`arXiv:2510.03607`).
- **Lean declarations**:
  - `Papers.arxiv_2510_03607.IsMultSemigroupWithUniformPointwise`
  - `Papers.arxiv_2510_03607.exists_standing_hypotheses_inhabited`
  - `Papers.arxiv_2510_03607.not_exists_continuous_generator_ce`
  - `Papers.arxiv_2510_03607.lem_msg2_disproof`
  - `Papers.arxiv_2510_03607.thm1_disproof`

#### Note

In the proof of Lemma 1 (`main.tex:456-464`), assuming $x_n \to x$ in $\Omega$ and
$\|\phi(x)z_0 - \phi(x_n)z_0\| \ge \varepsilon$ for a fixed vector $z_0 \in E$, the paper writes
$$\phi(x)z_0 = \lim_{t \downarrow 0} \frac{T_x(t)z_0 - z_0}{t} \quad\text{and}\quad
  \phi(x_n)z_0 = \lim_{t \downarrow 0} \frac{T_{x_n}(t)z_0 - z_0}{t} \quad \forall n \in \mathbb{N},$$
and then deduces (`main.tex:458-463`) that there exists a single $t_1 \in (0, 1]$ valid for all
$n \in \mathbb{N}$ such that
$$\varepsilon \le \left\|\frac{T_x(t)}{t}z_0 - \frac{T_{x_n}(t)}{t}z_0\right\| \quad
  \forall n \in \mathbb{N},\ 0 < t \le t_1.$$
However, the pointwise limits as $t \downarrow 0$ are not guaranteed to converge uniformly in $n$,
so a single $t_1$ independent of $n$ need not exist.

Moreover, the underlying conclusion of Lemma 1 (and hence of Theorem 1, whose proof at
`main.tex:469` invokes Lemma 1 directly) does not hold as stated even when $\Omega$ is compact
Hausdorff and $E$ is a complex Banach lattice:

1. Take $\Omega_0 := \mathbb{N} \cup \{\infty\}$ (`OnePoint ℕ`, compact Hausdorff) and
   $E_0 := C_0(\mathbb{N}, \mathbb{C})$.
2. For $t \ge 0$, define $m_t : \Omega_0 \to \mathcal{Z}(E_0)$ by $m_t(\infty) := I_{E_0}$ and
   $$m_t(n) := I_{E_0} + (e^{itn} - 1) P_n \quad (n \in \mathbb{N}),$$
   where $P_n(f) := f(n) e_n$ is the $n$-th coordinate projection on $C_0(\mathbb{N}, \mathbb{C})$.
3. Because $f(n) \to 0$ as $n \to \infty$ for every $f \in E_0$, $\|m_t(n)f - f\| \le 2|f(n)| \to 0$,
   so each $m_t$ is SOT-continuous on $\Omega_0$ and hence lies in
   $C_b(\Omega_0, \mathcal{Z}(E_0)_{\mathbf{s}})$ (`ceCbMap`).
4. For every $s \in C_0(\Omega_0, E_0)$, $s(n)(n) \to 0$ as $n \to \infty$ (from $s(n) \to s(\infty)$
   in norm and $s(\infty)(n) \to 0$), which implies strong continuity at $t = 0$ of
   $\mathcal{T}(t)s(x) := m_t(x)s(x)$ on $C_0(\Omega_0, E_0)$ (`ceCbMap_continuousAt_zero`).
5. For each fixed $x \in \Omega_0$, $t \mapsto m_t(x)$ is operator-norm continuous on $E_0$: constant
   at $x = \infty$ and exponential of $in P_n$ at $x = n$ (`ceCbMap_isMultSemigroupWithUniformPointwise`).
6. Yet any map $\phi : \Omega_0 \to \mathcal{Z}(E_0)_{\mathbf{s}}$ satisfying
   $m_t(x) = e^{t\phi(x)}$ for all $t \ge 0$ and $x \in \Omega_0$ must agree with the generator of
   the uniformly continuous pointwise semigroup at $t = 0$, forcing $\phi(n) = in P_n$ and hence
   $\|\phi(n)\| \ge n$ on the basis vector $e_n$. By the Banach–Steinhaus theorem, no
   SOT-continuous map on the compact space $\Omega_0$ can be unbounded in operator norm
   (`not_exists_continuous_generator_ce`).

Both Lemma 1 (`lem_msg2_disproof`) and Theorem 1 (`thm1_disproof`) are disproved under all standing
and local hypotheses, and `exists_standing_hypotheses_inhabited` verifies that those hypotheses are
jointly satisfied on the non-degenerate pair `OnePoint ℕ × C₀(ℕ, ℂ)` ($(\Omega_0, E_0)$). Note that
local existence at points of $\Omega_0$ holds (each $m_t(x) = e^{t \phi(x)}$ pointwise with
$\phi(n) = in P_n$, $\phi(\infty) = 0$), so the obstruction is specifically continuity of
$x \mapsto \phi(x)$ into $\mathcal{Z}(E_0)_{\mathbf{s}}$; strengthening the hypothesis to require
uniform continuity of $t \mapsto m_t(x)$ uniformly on compact subsets of $\Omega$ (equivalently,
local uniform boundedness of $\|\phi(x)\|$) would be a separate theorem not asserted in the paper.

**Downstream results**: Theorem 1 (`main.tex:204-223`) is formally refuted rather than formalized
conditionally; no other compiled claim in `main.tex` depends on Lemma 1 or Theorem 1. All sound
upstream and forward results (Definition 1, Proposition 2 (i)–(iv), Remark 3, Definition 4,
Proposition 5 (i)–(ii), and Section 5 (i)–(iv)) are formalized unconditionally.

---

### 2. Minor Formalization Notes

The following items reflect standard Lean typing and precision rather than differences from the source text:

- **Nontriviality and nonemptiness side conditions (Remark 3, Section 5 (ii), Section 5 (iv))**:
  Operator-norm equalities involving $\|q(x) I_E\| = |q(x)|$, $\|\mathcal{T}_{qI_E}(t)\| = e^{w t}$,
  and $\sigma(\mathcal{M}_{qI_E}) = \overline{q(\Omega)}$ require $E$ to be nontrivial (and $\Omega$
  nonempty for the supremum norm identity when $t = 0$ vs. $t > 0$); likewise, in Section 5 (iv),
  expressing $\sup_{j \in \mathrm{Fin}\, m}$ as a nonempty finite `Finset.univ.sup'` uses `[NeZero m]`,
  while the `iSup` and spectrum formulas hold for all $m \in \mathbb{N}$.
- **Local compactness of `K` in Section 5 (i)**: In Lean, every compact Hausdorff space
  (`[CompactSpace K] [T2Space K]`) is automatically a `LocallyCompactSpace K`, so Proposition 2
  and Proposition 5 apply directly without extra assumptions.
- **Interval integration in Proposition 5 (i) (`main.tex:400`)**: The paper checks the pointwise
  limit $\lim_{t \downarrow 0} t^{-1}(e^{t\phi(x)}s(x) - s(x)) = \phi(x)s(x)$ without explicitly
  justifying uniformity in $x \in \Omega$ for norm convergence in $C_0(\Omega, E)$. The
  formalization proves the full uniform norm limit using the Duhamel integral representation
  $e^{t\phi(x)}s(x) - s(x) = \int_0^t e^{u\phi(x)}(\phi(x)s(x))\,du$ combined with strong
  continuity of $\mathcal{T}_\phi$ on $\mathcal{M}_\phi s \in C_0(\Omega, E)$.

## Source & Attribution

- **Title**: *Multiplication Operator Semigroups on Banach lattice valued continuous function spaces*
- **Author(s)**: Tobi David Olabiyi
- **Copyright**: Copyright © 2025 Tobi David Olabiyi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.03607 (`arXiv:2510.03607v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Shared Complex Banach Lattice Foundations (`PaperLib/`)

- `PaperLib/Analysis/Normed/BanachLattice/Complex.lean`: `ComplexBanachLattice` class, modulus
  calculus, norm completeness, and canonical instances on `ℂ`, `C₀(Ω, E)`, `C(K, E)`, `∀ i, E i`,
  and `PiLp p E`.
- `PaperLib/Analysis/Normed/BanachLattice/Centre.lean`: `ComplexBanachLattice.IsCentralOperator`,
  the commutative Banach algebra `ComplexBanachLattice.Centre E`, Krein–Kakutani order-unit
  spectral representation, sharp modulus bound `modulus (T z) ≤ ‖T‖ • modulus z`, closedness,
  $C^*$ power norm identity `‖T ^ n‖ = ‖T‖ ^ n`, exponential norm scaling, and inverse-closedness.

### Paper Modules (`Papers/arxiv_2510_03607/`)

- `Papers/arxiv_2510_03607.lean`: Top-level umbrella re-exporting all five modules in
  `namespace Papers.arxiv_2510_03607`.
- `Papers/arxiv_2510_03607/Defs.lean`: `CentreSOT E` (strong operator topology on `Centre E` and
  Banach–Steinhaus compact norm bounds), `CbCentreSOT Ω E`, `multOp` (Definition 1), `multOpCLM`,
  `pointwiseExp`, `pointwiseExpCb`, and `multSemigroupOp` (Definition 4).
- `Papers/arxiv_2510_03607/MultiplicationOperators.lean`: Proposition 2 (i)–(iv) —
  compactly supported tensors, dense domain, closedness, boundedness/norm identity, bounded
  inverses, resolvent set, and spectrum of `multOp φ`.
- `Papers/arxiv_2510_03607/MultiplicationSemigroups.lean`: Section 3 (Remark 3, Proposition 5
  (i)–(ii)) — time factorization `t = n t₀ + r`, unbounded scalar families `q I_E`, strong
  continuity at `0`, `StronglyContinuousSemigroup` bundling `multSemigroup`, exact generator
  identification `(multSemigroup φ ht).complexGenerator ... = multOp φ`, and uniform continuity
  iff boundedness of `φ`.
- `Papers/arxiv_2510_03607/CharacterizationErrata.lean`: Exact standing/local hypothesis bundle
  `IsMultSemigroupWithUniformPointwise`, non-vacuity theorem
  `exists_standing_hypotheses_inhabited`, and standard-Lean-axiom counterexamples
  `lem_msg2_disproof` and `thm1_disproof`.
- `Papers/arxiv_2510_03607/Examples.lean`: Section 5 (i)–(iv) — compact domains
  `C(K, E)`, unbounded scalar multipliers `q I_E` with `natNegScalarMap` witness, diagonal
  $2 \times 2$ semigroup on $c_0(\mathbb{C}^2)$ with $\mathrm{diag}(in, -n^2)$, and finite
  diagonal block operators on $E^m$.

## Compiled Source Correspondence

| Source item (`main.tex`) | Lean declarations (`Papers.arxiv_2510_03607.*`) | Status |
|:--- |:--- |:--- |
| Section 1 (`main.tex:195-198`) | `ComplexBanachLattice.Centre`, `CentreSOT` | Formalized |
| Theorem 1 (`main.tex:204-223`) | `thm1_disproof`, `exists_standing_hypotheses_inhabited` | Formally refuted (`## Formalization Notes`) |
| Section 2 (`main.tex:234-242`) | `CbCentreSOT`, `multOpCLM`, `multOpCLM_mem_centre` | Formalized |
| Definition 1 (`main.tex:246-253`) | `multOpDomain`, `multOpApply`, `multOp` | Formalized |
| Proposition 2 (i) (`main.tex:263`) | `compactlySupported_mem_multOpDomain`, `dense_multOpDomain`, `isClosed_multOp` | Formalized |
| Proposition 2 (ii) (`main.tex:265-266`) | `multOp_bounded_iff`, `multOp_domain_eq_top_iff`, `norm_multOpCLM_eq`, `norm_multOpCLM_eq_iSup` | Formalized |
| Proposition 2 (iii) (`main.tex:268-270`) | `HasBoundedInverse`, `hasBoundedInverse_multOp_iff`, `eq_multOpCLM_of_hasBoundedInverse` | Formalized |
| Proposition 2 (iv) (`main.tex:271-274`) | `mem_resolventSet_multOp_iff`, `spectrum_multOp_eq`, `resolventSet_multOp_eq`, `resolvent_multOp_eq_multOpCLM` | Formalized |
| Section 3 intro (`main.tex:338-344`) | `pointwiseExp`, `multSemigroupOp`, `multSemigroupOp_mem_centre`, `norm_multSemigroupOp_eq_iSup` | Formalized |
| Remark 3 (`main.tex:346-356`) | `existsUnique_nat_mul_add_mem_Ioc`, `multSemigroupOp_eq_pow_comp_of_gt`, `scalarCentreMap`, `norm_multSemigroupOp_scalarCentreMap` | Formalized |
| Definition 4 (`main.tex:363-367`) | `pointwiseExpCb`, `multSemigroupOp`, `multSemigroup` | Formalized |
| Proposition 5 (i) (`main.tex:375-377`) | `multSemigroupOp_continuousAt_zero`, `multSemigroup_generator_eq`, `multSemigroup_complexGenerator_eq` | Formalized |
| Proposition 5 (ii) (`main.tex:379`) | `multSemigroupOp_continuous_iff`, `multSemigroupOp_eq_exp_of_cb`, `multSemigroupOp_continuous_of_cb` | Formalized |
| Lemma 1 (`main.tex:433-442`) | `lem_msg2_disproof`, `not_exists_continuous_generator_ce` | Formally refuted (`## Formalization Notes`) |
| Example (i) (`main.tex:480`) | `compact_cbCentreSOT_exists`, `compact_multOp_domain_eq_top`, `compact_multSemigroupOp_continuous`, `compactContinuousMapMultOpCLM` | Formalized |
| Example (ii) (`main.tex:482-484`) | `multSemigroupOp_scalarCentreMap_apply`, `spectrum_multOp_scalarCentreMap`, `norm_multSemigroupOp_scalarCentreMap_eq`, `natNegScalarMap` | Formalized |
| Example (iii) (`main.tex:485-488`) | `diag2Op`, `diag2SeqMap`, `diag2ExampleSeq`, `diag2Example_semigroup_apply_zero`, `diag2Example_semigroup_apply_one`, `diag2Example_complexGenerator_eq` | Formalized |
| Example (iv) (`main.tex:490-495`) | `continuousMapFinEquiv`, `diagBlockOp`, `exp_diagBlockOp_eq_diagBlockOp`, `spectrum_diagBlockOp`, `norm_exp_diagBlockOp_eq_iSup`, `norm_exp_diagBlockOp_eq_sup'` | Formalized |

## Verification

All Lean modules compile without `sorry` and pass scoped `lake build`, `runLinter`, `module-system`,
`axioms`, and static hygiene checks strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
